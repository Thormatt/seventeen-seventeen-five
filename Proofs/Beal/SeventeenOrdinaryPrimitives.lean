module

public import Proofs.Beal.SeventeenSignedGoodPoint

/-! # Local injectivity of the two ordinary-disk primitives -/

@[expose] public section
namespace Proofs.Beal.SeventeenOrdinaryPrimitives

open PowerSeries SeventeenSignedGoodPoint SeventeenAbelDiskPullback SeventeenDiskEvaluation
open SeventeenReductionCharts IsUltrametricDist
noncomputable section

section Branch
variable {O : Type*} [CommRing O]

/-- The ordinate in the disk about (q,y), and the coefficient of dx in dx/(2Y). -/
structure Branch (π q y : O) where
  ordinate : O⟦X⟧
  density : O⟦X⟧
  center : constantCoeff ordinate=y
  curve : ordinate^2=quintic 1 (C π) (C q+X) 1
  reciprocal : (2*ordinate)*density=1

theorem branch_exists (π q y : O) (on : y^2=quintic 1 π q 1) (simple : IsUnit (2*y)) :
    Nonempty (Branch π q y) := by
  let F := quintic (1:O⟦X⟧) (C π) (C q+X) 1
  have f0 : constantCoeff F=y^2 := by simp [F,quintic,map_ofNat,on]
  let f : Polynomial O⟦X⟧ := Polynomial.X^2-Polynomial.C F
  let J : Ideal O⟦X⟧ := Ideal.span {X}
  have mon : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2≠0)
  have root : f.eval (C y)∈J := by rw [Ideal.mem_span_singleton,X_dvd_iff]; simp [f,f0]
  have der : IsUnit (f.derivative.eval (C y)) := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [f,Polynomial.derivative_X_pow,map_ofNat,one_add_one_eq_two] using simple
  obtain ⟨Y,hY,eq⟩ := HenselianRing.is_henselian f mon (C y) root (der.map (Ideal.Quotient.mk J))
  rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at eq
  have u : IsUnit (2*Y) := isUnit_iff_constantCoeff.mpr (by simpa [map_ofNat,eq] using simple)
  exact ⟨⟨Y,↑u.unit⁻¹,eq,by simpa [f,Polynomial.IsRoot.def,sub_eq_zero] using hY,
    by simpa only [u.unit_spec] using u.unit.mul_inv⟩⟩

end Branch

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable [NormedAlgebra ℚ_[5] K] [CompleteSpace K]

omit [IsUltrametricDist K] [CharZero K] [CompleteSpace K] in
private theorem denominator (n : ℕ) (hn : 0<n) : ‖(n:K)⁻¹‖≤n := by
  have fin : FiniteMultiplicity 5 n := Nat.finiteMultiplicity_iff.mpr ⟨by decide,hn⟩
  obtain ⟨u,hu,prime⟩ := fin.exists_eq_pow_mul_and_not_dvd
  let e := multiplicity 5 n
  change n=5^e*u at hu
  have un : ‖(u:ℚ_[5])‖=1 := Padic.norm_natCast_eq_one_iff.mpr
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr prime)
  rw [norm_inv,←map_natCast (algebraMap ℚ_[5] K) n,norm_algebraMap',hu,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,
    show ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ from Padic.norm_p (p:=5),un,mul_one,inv_pow,inv_inv]
  exact_mod_cast (Nat.le_of_dvd hn (show 5^e∣n from ⟨u,hu⟩)).trans_eq hu

def primitive (F : (IntRing K)⟦X⟧) (x : K) := seriesValue (integral (map inc F)) x

omit [CompleteSpace K] [CharZero K] in
private theorem coeff_bound (F : (IntRing K)⟦X⟧) (n : ℕ) : ‖coeff n (integral (map inc F))‖≤n := by
  cases n with
  | zero => simp [integral]
  | succ k =>
    rw [integral,coeff_mk]
    change ‖coeff k (map inc F) / ((k+1:ℕ):K)‖≤_
    rw [coeff_map,div_eq_mul_inv,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖inc (coeff k F)‖≤1 from (coeff k F).property)).trans
      (denominator _ (Nat.succ_pos _))

omit [CharZero K] in
theorem primitive_sum (F : (IntRing K)⟦X⟧) {x : K} (hx : ‖x‖<1) :
    HasSum (fun n => coeff n (integral (map inc F))*x^n) (primitive F x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (g:=fun n : ℕ => (n:ℝ)*‖x‖^n)
  · simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (r:=‖x‖) (by simpa using hx)
  · intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (coeff_bound F n) (by positivity)

omit [CompleteSpace K] [NormedAlgebra ℚ_[5] K] [CharZero K] in
private theorem power_difference (u v : K) {r : ℝ} (r0 : 0≤r) (hu : ‖u‖≤r) (hv : ‖v‖≤r) (n : ℕ) :
    ‖u^(n+1)-v^(n+1)‖≤r^n*‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1+1)-v^(n+1+1)=u^(n+1)*(u-v)+(u^(n+1)-v^(n+1))*v by ring]
    apply (norm_add_le_max ..).trans (max_le _ _)
    · rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
    · rw [norm_mul]
      exact (mul_le_mul ih hv (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring)

private theorem tail_constant (k : ℕ) : ((k+2:ℕ):ℝ)*(1/4:ℝ)^(k+1)≤1/2 := by
  have natural : k+2≤2^(k+1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self : k+1<2^(k+1))
  have real : ((k+2:ℕ):ℝ)≤(2:ℝ)^(k+1) := by exact_mod_cast natural
  calc
    _ ≤ (2:ℝ)^(k+1)*(1/4:ℝ)^(k+1) := mul_le_mul_of_nonneg_right real (by positivity)
    _ = (1/2:ℝ)^(k+1) := by rw [←mul_pow]; norm_num
    _ ≤ 1/2 := by rw [pow_succ]; exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

/-- After removing the linear term, an ordinary primitive has Lipschitz
constant at most one half on the closed ball of radius one quarter. -/
theorem primitive_remainder (F : (IntRing K)⟦X⟧) (u v : K) (hu : ‖u‖≤1/4) (hv : ‖v‖≤1/4) :
    ‖primitive F u-primitive F v-inc (constantCoeff F)*(u-v)‖ ≤ (1/2:ℝ)*‖u-v‖ := by
  let P := integral (map inc F)
  let f (n : ℕ) := coeff n P*u^n-coeff n P*v^n
  have sum : HasSum f (primitive F u-primitive F v) :=
    (primitive_sum F (hu.trans_lt (by norm_num))).sub (primitive_sum F (hv.trans_lt (by norm_num)))
  have first : ∑ j ∈ Finset.range 2, f j=inc (constantCoeff F)*(u-v) := by
    simp [Finset.sum_range_succ,f,P,integral,coeff_zero_eq_constantCoeff_apply,sub_eq_add_neg,mul_add]
    rfl
  have tail := (hasSum_nat_add_iff' 2).mpr sum
  rw [first] at tail
  rw [←tail.tsum_eq]
  apply norm_tsum_le_of_forall_le
  intro k
  change ‖coeff (k+2) P*u^(k+2)-coeff (k+2) P*v^(k+2)‖≤_
  rw [←mul_sub,norm_mul]
  have d := power_difference u v (by norm_num : (0:ℝ)≤1/4) hu hv (k+1)
  calc
    _ ≤ ((k+2:ℕ):ℝ)*((1/4:ℝ)^(k+1)*‖u-v‖) :=
      mul_le_mul (coeff_bound F _) d (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (tail_constant _) (norm_nonneg _)

def moment (q : IntRing K) (F : (IntRing K)⟦X⟧) := (C q+X)*F

/-- The coordinate pair formed by the integrals of dx/(2Y) and x dx/(2Y)
in the two different ordinary residue disks. -/
def chart (q₁ q₂ : IntRing K) (F G : (IntRing K)⟦X⟧) (p : K×K) : K×K :=
  (primitive F p.1+primitive G p.2,primitive (moment q₁ F) p.1+primitive (moment q₂ G) p.2)

private theorem row_bound (F G : (IntRing K)⟦X⟧) (x y x' y' : K)
    (hx : ‖x‖≤1/4) (hy : ‖y‖≤1/4) (hx' : ‖x'‖≤1/4) (hy' : ‖y'‖≤1/4)
    (eq : primitive F x+primitive G y=primitive F x'+primitive G y') :
    ‖inc (constantCoeff F)*(x-x')+inc (constantCoeff G)*(y-y')‖ ≤ (1/2:ℝ)*max ‖x-x'‖ ‖y-y'‖ := by
  let a := inc (constantCoeff F)*(x-x')
  let b := inc (constantCoeff G)*(y-y')
  have e : a+b= -((primitive F x-primitive F x'-a)+(primitive G y-primitive G y'-b)) := by linear_combination eq
  change ‖a+b‖≤_
  rw [e,norm_neg]
  apply (norm_add_le_max ..).trans (max_le _ _)
  · exact (primitive_remainder F x x' hx hx').trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  · exact (primitive_remainder G y y' hy hy').trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))

theorem chart_injective (q₁ q₂ : IntRing K) (F G : (IntRing K)⟦X⟧)
    (sep : ‖inc q₂-inc q₁‖=1) (f1 : ‖inc (constantCoeff F)‖=1) (g1 : ‖inc (constantCoeff G)‖=1) :
    Set.InjOn (chart q₁ q₂ F G) {p : K×K | ‖p.1‖≤1/4 ∧ ‖p.2‖≤1/4} := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ eq
  let A := inc (constantCoeff F)*(x-x')
  let B := inc (constantCoeff G)*(y-y')
  let r := (1/2:ℝ)*max ‖x-x'‖ ‖y-y'‖
  have h : ‖A+B‖≤r := row_bound F G _ _ _ _ hx hy hx' hy' (congrArg Prod.fst eq)
  have m := row_bound (moment q₁ F) (moment q₂ G) _ _ _ _ hx hy hx' hy' (congrArg Prod.snd eq)
  simp only [moment,map_mul,map_add,constantCoeff_C,constantCoeff_X,add_zero,mul_assoc] at m
  change ‖inc q₁*A+inc q₂*B‖≤r at m
  have control (q : IntRing K) : ‖inc q*(A+B)-(inc q₁*A+inc q₂*B)‖≤r := by
    rw [sub_eq_add_neg]
    apply (norm_add_le_max ..).trans (max_le _ (by simpa only [norm_neg] using m))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖inc q‖≤1 from q.property)).trans h
  have one := control q₂
  have two := control q₁
  rw [show inc q₂*(A+B)-(inc q₁*A+inc q₂*B)=(inc q₂-inc q₁)*A by ring,norm_mul,sep,one_mul,
    show ‖A‖=‖x-x'‖ by dsimp only [A]; rw [norm_mul,f1,one_mul]] at one
  rw [show inc q₁*(A+B)-(inc q₁*A+inc q₂*B)= -((inc q₂-inc q₁)*B) by ring,norm_neg,norm_mul,
    sep,one_mul,show ‖B‖=‖y-y'‖ by dsimp only [B]; rw [norm_mul,g1,one_mul]] at two
  have small := max_le one two
  dsimp only [r] at small
  have zero : max ‖x-x'‖ ‖y-y'‖≤0 := by linarith
  exact Prod.ext (sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_left ..).trans zero)))
    (sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_right ..).trans zero)))

omit [CharZero K] [NormedAlgebra ℚ_[5] K] in
/-- The analytic functions obtained from the Hensel lift are the ordinate on
the good curve and the coefficient of its first regular differential. -/
theorem eval_branch {π q y : IntRing K} (B : Branch π q y) {z : K} (hz : ‖z‖<1) :
    (evalDisk z hz B.ordinate)^2=quintic 1 (inc π) (inc q+z) 1 ∧
    (2*evalDisk z hz B.ordinate)*evalDisk z hz B.density=1 := by
  constructor
  · simpa only [quintic,map_pow,map_one,map_mul,map_ofNat,map_add,eval_X,eval_C] using
      congrArg (evalDisk z hz) B.curve
  · simpa only [map_mul,map_ofNat,map_one] using congrArg (evalDisk z hz) B.reciprocal

omit [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[5] K] in
private theorem curve_unit (π q : IntRing K) (small : ‖inc π‖<1)
    (base : ‖inc (q^5+q)‖=1) : ‖inc (quintic 1 π q 1)‖=1 := by
  let w := π^2*q^4+2*π*q^3+2*q^2
  have eq : quintic 1 π q 1=(q^5+q)+π*w := by unfold quintic w; ring
  have err : ‖inc (π*w)‖<1 := by
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖inc w‖≤1 from w.property)).trans_lt small
  apply le_antisymm (show ‖inc (quintic 1 π q 1)‖≤1 from (quintic 1 π q 1).property)
  by_contra! below
  have recover : inc (q^5+q)=inc (quintic 1 π q 1)+ -(inc (π*w)) := by rw [eq,map_add inc (q^5+q) (π*w),add_neg_cancel_right]
  have too := (norm_add_le_max (inc (quintic 1 π q 1)) (-(inc (π*w)))).trans_lt
    (max_lt below (by simpa only [norm_neg] using err))
  rw [←recover,base] at too
  exact lt_irrefl _ too

omit [CompleteSpace K] [NormedAlgebra ℚ_[5] K] [CharZero K] in
private theorem branch_at [IsAlgClosed K] (π q : IntRing K)
    (on : ‖inc (quintic 1 π q 1)‖=1) (two : ‖(2:K)‖=1) :
    ∃ y : IntRing K, ∃ B : Branch π q y, ‖inc (constantCoeff B.density)‖=1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (inc (quintic 1 π q 1)) (by decide : 0<2)
  have nr : ‖r‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2≠0)).mp
    (by rwa [←norm_pow,hr])
  let y : IntRing K := ⟨r,nr.le⟩
  have unit : ‖inc (2*y)‖=1 := by rw [map_mul,map_ofNat,norm_mul,two,one_mul]; exact nr
  have simple : IsUnit (2*y) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(inc (2*y))⁻¹,show ‖(inc (2*y))⁻¹‖≤1 by rw [norm_inv,unit,inv_one]⟩,?_⟩
    exact Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)))
  obtain ⟨B⟩ := branch_exists π q y (Subtype.ext hr) simple
  refine ⟨y,B,?_⟩
  have e := congrArg (fun F => inc (constantCoeff F)) B.reciprocal
  simp only [map_mul,map_one,map_ofNat,B.center] at e
  rw [←map_ofNat inc 2,←map_mul] at e
  have n := congrArg norm e
  rwa [norm_mul,unit,one_mul,norm_one] at n

/-- For every allowed good model over the completed algebraic closure the two
actual differential primitives distinguish nearby displacements above 2 and 3. -/
theorem ordinary_disks (π : IntRing ℂ_[5]) (small : ‖inc π‖<1) :
    ∃ y z : IntRing ℂ_[5], ∃ B : Branch π 2 y, ∃ C : Branch π 3 z,
      Set.InjOn (chart 2 3 B.density C.density)
        {p : ℂ_[5] × ℂ_[5] | ‖p.1‖≤1/4 ∧ ‖p.2‖≤1/4} := by
  have nat_norm (n : ℕ) (cop : Nat.Coprime 5 n) : ‖(n:ℂ_[5])‖=1 := by
    rw [←map_natCast (algebraMap ℚ_[5] ℂ_[5]) n,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr cop
  have two := nat_norm 2 (by decide)
  have qs (q n : ℕ) (e : q^5+q=n) (cop : Nat.Coprime 5 n) :
      ‖inc ((q:IntRing ℂ_[5])^5+(q:IntRing ℂ_[5]))‖=1 := by
    rw [←Nat.cast_pow,←Nat.cast_add,e,map_natCast]
    exact nat_norm n cop
  obtain ⟨y,B,hB⟩ := branch_at π 2 (curve_unit π 2 small (qs 2 34 (by decide) (by decide))) two
  obtain ⟨z,C,hC⟩ := branch_at π 3 (curve_unit π 3 small (qs 3 246 (by decide) (by decide))) two
  exact ⟨y,z,B,C,chart_injective 2 3 _ _ (by rw [map_ofNat,map_ofNat]; norm_num) hB hC⟩

end
end Proofs.Beal.SeventeenOrdinaryPrimitives
