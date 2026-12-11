module

public import Proofs.Beal.SeventeenAbelDiskPullback
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # Numerical evaluation of the good primitives at integral octic parameters -/

@[expose] public section
namespace Proofs.Beal.SeventeenDiskEvaluation

open PowerSeries IsUltrametricDist SeventeenAbelDiskPullback SeventeenDiskPrimitives
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem power_bound (g : K⟦X⟧) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (bound : ∀ k, ‖coeff k g‖ ≤ a*b^k) (n k : ℕ) :
    ‖coeff k (g^n)‖ ≤ a^n*b^k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k=0 <;> simp [coeff_one,hk,pow_nonneg hb]
  | succ n ih =>
    rw [pow_succ,coeff_mul]
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro ij hij
    have e := Finset.mem_antidiagonal.mp hij
    rw [norm_mul]
    calc
      _ ≤ (a^n*b^ij.1)*(a*b^ij.2) := mul_le_mul (ih _) (bound _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [←e,pow_add,pow_succ]; ring

/-- Sum of the evaluated monomials; convergence is established in the theorems below. -/
def seriesValue (g : K⟦X⟧) (v : K) := ∑' k, coeff k g*v^k

section Composition
variable [CompleteSpace K]

private theorem eval_power (g : K⟦X⟧) (v : K) (hv : ‖v‖≤1) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hb1 : b<1)
    (bound : ∀ k, ‖coeff k g‖ ≤ a*b^k) (n : ℕ) :
    HasSum (fun k => coeff k (g^n)*v^k) ((seriesValue g v)^n) := by
  have normable (l : ℕ) : Summable fun k => ‖coeff k (g^l)*v^k‖ := by
    apply ((summable_geometric_of_lt_one hb hb1).mul_left (a^l)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
      (power_bound g ha hb bound l k)
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    have eq (k : ℕ) : coeff k (1:K⟦X⟧)*v^k=(if k=0 then 1 else 0) := by
      by_cases h : k=0 <;> simp [coeff_one,h]
    simpa only [eq] using (hasSum_ite_eq 0 (1:K))
  | succ n ih =>
    rw [pow_succ g,pow_succ (seriesValue g v)]
    have eq (k : ℕ) : coeff k (g^n*g)*v^k =
        ∑ ij ∈ Finset.antidiagonal k, (coeff ij.1 (g^n)*v^ij.1)*(coeff ij.2 g*v^ij.2) := by
      rw [coeff_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [←Finset.mem_antidiagonal.mp hij,pow_add]
      ring
    have a1 : Summable fun k => ‖coeff k g*v^k‖ := by simpa only [pow_one] using normable 1
    rw [←ih.tsum_eq,seriesValue,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (normable n) a1]
    simp_rw [eq]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (normable n) a1).of_norm.hasSum

/-- Numerical substitution on the closed unit disk. The geometric coefficient
bound on the inner series controls every row of the double sum uniformly. -/
theorem sum_substitution (f g : K⟦X⟧) (hg : constantCoeff g=0) {a b : ℝ}
    (ha : 0≤a) (ha1 : a<1) (hb : 0≤b) (hb1 : b<1)
    (inner : ∀ k, ‖coeff k g‖ ≤ a*b^k) (outer : ∀ n : ℕ, ‖coeff n f‖ ≤ n)
    (v : K) (hv : ‖v‖≤1) {value : K}
    (total : HasSum (fun k => coeff k (f.subst g)*v^k) value) :
    HasSum (fun n => coeff n f*(seriesValue g v)^n) value := by
  let term (n k : ℕ) := coeff n f*(coeff k (g^n)*v^k)
  have big : Summable fun n : ℕ => (n:ℝ)*a^n := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (r:=a)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg ha] using ha1)
  have both : Summable (Function.uncurry term) := by
    apply Summable.of_norm_bounded (big.mul_of_nonneg (summable_geometric_of_lt_one hb hb1)
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ha n)) (fun k => pow_nonneg hb k))
    rintro ⟨n,k⟩
    change ‖coeff n f*(coeff k (g^n)*v^k)‖ ≤ _
    rw [norm_mul,norm_mul,norm_pow]
    have hk := (mul_le_of_le_one_right (norm_nonneg (coeff k (g^n))) (pow_le_one₀ (norm_nonneg _) hv (n:=k))).trans
      (power_bound g ha hb inner n k)
    exact (mul_le_mul (outer n) hk (by positivity) (Nat.cast_nonneg _)).trans_eq (mul_assoc ..).symm
  have row (n : ℕ) := (eval_power g v hv ha hb hb1 inner n).mul_left (coeff n f)
  have sub := HasSubst.of_constantCoeff_zero' hg
  have col (k : ℕ) : ∑' n, term n k=coeff k (f.subst g)*v^k := by
    simp only [term,←mul_assoc,tsum_mul_right,coeff_subst' sub]
    congr 1
    simpa only [smul_eq_mul] using tsum_eq_finsum (coeff_subst_finite' sub f k)
  have h := both.hasSum.prod_fiberwise row
  have equality : ∑' n, coeff n f*(seriesValue g v)^n=value := by
    calc
      _ = ∑' n, ∑' k, term n k := tsum_congr (fun n => (row n).tsum_eq.symm)
      _ = ∑' k, ∑' n, term n k := both.tsum_comm.symm
      _ = value := by simp only [col,total.tsum_eq]
  exact equality ▸ h.summable.hasSum

end Composition

private def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖≤1}
  add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by change ‖x*y‖≤1; rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx
  one_mem' := norm_one.le
  zero_mem' := by simp
  neg_mem' {x} hx := by change ‖-x‖≤1; rwa [norm_neg]

private abbrev inc := (integers K).subtype

variable [CharZero K]

private theorem two_unit (h : ‖(2:K)‖=1) : IsUnit (2:integers K) := by
  let z : integers K := ⟨(2:K)⁻¹,by change ‖(2:K)⁻¹‖≤1; rw [norm_inv,h,inv_one]⟩
  apply isUnit_iff_exists_inv.mpr
  exact ⟨z,Subtype.ext (mul_inv_cancel₀ (two_ne_zero : (2:K)≠0))⟩

omit [IsUltrametricDist K] in
private theorem unique_root {F B E : K⟦X⟧}
    (b0 : constantCoeff B=1) (e0 : constantCoeff E=1)
    (hb : B^2*F=1) (he : E^2*F=1) : B=E := by
  have nz : F≠0 := fun h => by simp [h] at hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ nz (hb.trans he.symm)) with h|h
  · exact h
  · have eq := congrArg constantCoeff h
    rw [b0,map_neg,e0] at eq
    exact False.elim ((two_ne_zero : (2:K)≠0) (by linear_combination eq))

private theorem sub_constant {A : Type*} [CommRing A] {z : A⟦X⟧} (hz : constantCoeff z=0) (f : A⟦X⟧) :
    constantCoeff (f.subst z)=constantCoeff f := constantCoeff_subst_of_constantCoeff_zero hz f

private theorem lift_root {f : (integers K)⟦X⟧} (hf : constantCoeff f=1)
    (two : ‖(2:K)‖=1) : ∃ B : (integers K)⟦X⟧, constantCoeff B=1 ∧ B^2*f=1 := by
  obtain ⟨g,h0,he,_⟩ := reciprocal_branch (two_unit two)
  let z := f-1
  have z0 : constantCoeff z=0 := by simp [z,hf]
  let hs := HasSubst.of_constantCoeff_zero' z0
  let sub := substAlgHom (R:=integers K) hs
  have subX : sub X=z := substAlgHom_X hs
  use sub g
  constructor
  · rw [show sub g=g.subst z by simp only [sub,coe_substAlgHom],sub_constant z0,h0]
  · simpa only [map_mul,map_pow,map_add,map_one,subX,z,add_sub_cancel] using congrArg sub he

open SeventeenReductionCharts

private theorem good_bound (a π : K) (ha : ‖a‖≤1) (hπ : ‖π‖≤1) (two : ‖(2:K)‖=1) (k : ℕ) :
    ‖coeff k (goodReciprocal a π)‖≤1 := by
  let a' : integers K := ⟨a,ha⟩
  let π' : integers K := ⟨π,hπ⟩
  let F : (integers K)⟦X⟧ := quintic (C a') (C π') 1 (X^2)
  have eq : map inc F=goodSquare a π := by simp [F,goodSquare,quintic,a',π',inc,map_ofNat]
  obtain ⟨B,b0,he⟩ := lift_root (f:=F) (by simp [F,quintic]) two
  obtain ⟨e0,eh⟩ := inverseRoot_spec (goodSquare a π) (good_constant a π)
  have id : (map inc) B=goodReciprocal a π := unique_root (by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,b0,map_one])
    e0 (by simpa only [map_mul,map_pow,eq,map_one] using congrArg (map inc) he) eh
  rw [←id,coeff_map]
  exact (coeff k B).property

private theorem center_bound (δ : K) (two : ‖(2:K)‖=1) {b : ℝ} (hb : 0≤b)
    (hδ : ‖δ‖≤b^2) (k : ℕ) : ‖coeff k (centerFactor δ)‖≤b^k := by
  obtain ⟨G,g0,gs,_⟩ := reciprocal_branch (two_unit two)
  let g := rescale δ (map inc G)
  let xx : K⟦X⟧ := X^2
  have hx : HasSubst xx := HasSubst.X_pow (by decide : 2≠0)
  let sub := substAlgHom (R:=K) hx
  have subX : sub X=xx := substAlgHom_X hx
  have mapX : rescale δ X=C δ*X := by simp [rescale_X]
  have r0 : constantCoeff (sub g)=1 := by
    rw [show sub g=g.subst xx by simp only [sub,coe_substAlgHom],sub_constant (show constantCoeff xx=0 by simp [xx])]
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_map,coeff_zero_eq_constantCoeff_apply,g0]
    simp
  have r2 : (sub g)^2*(1+C δ*X^2)=1 := by
    have e := congrArg (fun f : (integers K)⟦X⟧ => sub (rescale δ (map inc f))) gs
    have c : sub (C δ)=C δ := sub.commutes δ
    simpa only [map_mul,map_pow,map_add,map_one,map_X,mapX,subX,c,xx,g] using e
  obtain ⟨e0,es⟩ := center_spec δ
  rw [←unique_root r0 e0 r2 es,show sub g=g.subst (X^2) by simp only [sub,xx,coe_substAlgHom],coeff_subst_X_pow (by decide : 2≠0)]
  split_ifs with hd
  · rw [Algebra.algebraMap_self_apply,coeff_rescale,coeff_map,norm_mul,norm_pow]
    calc
      _ ≤ ‖δ‖^(k/2) := mul_le_of_le_one_right (by positivity) (coeff (k/2) G).property
      _ ≤ (b^2)^(k/2) := pow_le_pow_left₀ (norm_nonneg _) hδ _
      _ = b^k := by rw [←pow_mul,Nat.mul_div_cancel' hd]
  · simp [pow_nonneg hb]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable [NormedAlgebra ℚ_[5] K]

omit [IsUltrametricDist K] [CharZero K] in
private theorem denominator_bound (n : ℕ) (hn : 0<n) : ‖(n:K)⁻¹‖ ≤ n := by
  have finite : FiniteMultiplicity 5 n := Nat.finiteMultiplicity_iff.mpr ⟨by decide,hn⟩
  obtain ⟨u,hu,unit⟩ := finite.exists_eq_pow_mul_and_not_dvd
  let e := multiplicity 5 n
  change n=5^e*u at hu
  have unitNorm : ‖(u:ℚ_[5])‖=1 := Padic.norm_natCast_eq_one_iff.mpr
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr unit)
  have eq : ‖(n:K)‖=‖(n:ℚ_[5])‖ := by
    rw [←norm_algebraMap' K (n:ℚ_[5]),map_natCast]
  rw [norm_inv,eq,hu,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,
    show ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ from Padic.norm_p (p:=5),unitNorm,mul_one,inv_pow,inv_inv]
  exact_mod_cast (Nat.le_of_dvd hn (show 5^e∣n from ⟨u,hu⟩)).trans_eq hu

omit [IsUltrametricDist K] [CharZero K] in
private theorem norm_two : ‖(2:K)‖=1 := by
  rw [←map_ofNat (algebraMap ℚ_[5] K) 2,norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff (p:=5) (n:=2) |>.mpr (by decide)

omit [IsUltrametricDist K] [CharZero K] in
private theorem primitive_bound (B : K⟦X⟧) (bounded : ∀ k, ‖coeff k B‖≤1) (r n : ℕ) :
    ‖coeff n (integral (X^r*B))‖ ≤ n := by
  cases n with
  | zero => simp [integral]
  | succ k =>
    rw [integral,coeff_mk]
    change ‖coeff k (X^r*B)/((k+1:ℕ):K)‖ ≤ _
    have h : ‖coeff k (X^r*B)‖≤1 := by
      rw [coeff_X_pow_mul']
      split_ifs <;> simp [bounded]
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (denominator_bound _ (Nat.succ_pos _))

private theorem chart_bound (μ δ : K) (hm : ‖μ‖<1) (hd : ‖δ‖<1) :
    ∃ a b : ℝ, 0≤a ∧ a<1 ∧ 0≤b ∧ b<1 ∧
      ∀ k, ‖coeff k (chartParameter μ δ)‖ ≤ a*b^k := by
  let b := (1+max ‖μ‖ ‖δ‖)/2
  have bn : 0<b := by dsimp [b]; positivity
  have m := le_max_left ‖μ‖ ‖δ‖
  have d := le_max_right ‖μ‖ ‖δ‖
  have top := max_lt hm hd
  have b1 : b<1 := by dsimp [b]; linarith
  have mb : ‖μ‖<b := by dsimp [b]; linarith
  have db : ‖δ‖ ≤ b^2 := by
    dsimp [b]; nlinarith [sq_nonneg (1-max ‖μ‖ ‖δ‖)]
  refine ⟨‖μ‖/b,b,by positivity,(div_lt_one bn).mpr mb,bn.le,b1,?_⟩
  intro k
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,parameter_zero,norm_zero]
    positivity
  | succ k =>
    rw [chartParameter,mul_assoc,coeff_C_mul,show X*centerFactor δ=X^1*centerFactor δ by rw [pow_one],
      coeff_X_pow_mul,norm_mul]
    calc
      _ ≤ ‖μ‖*b^k := mul_le_mul_of_nonneg_left (center_bound δ (norm_two (K:=K)) bn.le db k) (norm_nonneg _)
      _ = ‖μ‖/b*b^(k+1) := by rw [pow_succ]; field_simp

open SeventeenFiveCompletion SeventeenOcticPrimitives SeventeenRamifiedParameter

/-- The good primitives themselves, evaluated at the signed good parameter,
have the stated values even when the original octic parameter is a unit. -/
theorem octic_good_integrals [CompleteSpace K] (i : R →+* K) (ci : Continuous i)
    (a π θ μ : K) (ha : a*π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -i (curveConstant five))
    (aa : ‖a‖≤1) (pp : ‖π‖≤1) (smallμ : ‖μ‖<1) (smallδ : ‖i origin-θ‖<1)
    (S G : R⟦X⟧) (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10)
    (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0) (v : R) (hv : ‖i v‖≤1) :
    let g := chartParameter μ (i origin-θ)
    let s := seriesValue g (i v)
    let B := goodReciprocal a π
    HasSum (fun n => coeff n g*i v^n) s ∧ ‖s‖<1 ∧
    HasSum (fun n => coeff n (integral (X^2*B))*s^n) (μ^3*i (D.value 0 v)) ∧
    HasSum (fun n => coeff n (integral B)*s^n) (μ*(i (I.value 0 v)+(i origin-θ)*i (D.value 0 v))) := by
  dsimp only
  let g := chartParameter μ (i origin-θ)
  obtain ⟨a',b',a0,a1,b0,b1,bound⟩ := chart_bound μ (i origin-θ) smallμ smallδ
  obtain ⟨first,second⟩ := octic_sums i ci a π θ μ ha hm ht S G s0 inv square D I v
  have bb := good_bound a π aa pp (norm_two (K:=K))
  have eval := eval_power g (i v) hv a0 b0 b1 bound 1
  refine ⟨by simpa only [pow_one] using eval,?_,?_,?_⟩
  · apply lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le (C:=a') ?_) a1
    intro k
    rw [norm_mul,norm_pow]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
      (bound k)).trans (mul_le_of_le_one_right a0 (pow_le_one₀ b0 b1.le))
  · exact sum_substitution _ g (parameter_zero ..) a0 a1 b0 b1 bound
      (primitive_bound _ bb 2) (i v) hv first
  · apply sum_substitution _ g (parameter_zero ..) a0 a1 b0 b1 bound _ (i v) hv second
    simpa only [pow_zero,one_mul] using primitive_bound _ bb 0

end
end Proofs.Beal.SeventeenDiskEvaluation
