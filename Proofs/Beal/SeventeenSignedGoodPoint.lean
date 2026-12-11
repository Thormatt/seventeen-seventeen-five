module

public import Proofs.Beal.SeventeenChartClassAddition

/-! # The signed good-disk coordinates of the original octic point -/

@[expose] public section
namespace Proofs.Beal.SeventeenSignedGoodPoint

open PowerSeries SeventeenDiskEvaluation SeventeenReductionCharts SeventeenAbelDiskPullback
open SeventeenDiskPrimitives IsUltrametricDist
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The coefficient valuation ring of a nonarchimedean normed field. -/
abbrev IntRing (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  (NormedField.valuation (K:=K)).valuationSubring

abbrev inc := (IntRing K).toSubring.subtype

omit [CompleteSpace K] in
private theorem term_bound (F : (IntRing K)⟦X⟧) (z : K) (n : ℕ) :
    ‖inc (coeff n F)*z^n‖≤‖z‖^n := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (show ‖inc (coeff n F)‖≤1 from (coeff n F).property)

omit [CompleteSpace K] in
private theorem absolute (F : (IntRing K)⟦X⟧) {z : K} (hz : ‖z‖<1) :
    Summable fun n => ‖inc (coeff n F)*z^n‖ :=
  (summable_geometric_of_lt_one (norm_nonneg _) hz).of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound F z)

/-- Evaluation of an integral series on the open disk. -/
def evalDisk (z : K) (hz : ‖z‖<1) : (IntRing K)⟦X⟧ →+* K where
  toFun F := ∑' n, inc (coeff n F)*z^n
  map_one' := by
    have e (n : ℕ) : inc (coeff n (1:(IntRing K)⟦X⟧))*z^n=(if n=0 then 1 else 0) := by
      by_cases h : n=0 <;> simp [coeff_one,h]
    simpa only [e] using (hasSum_ite_eq 0 (1:K)).tsum_eq
  map_zero' := by simp
  map_add' F G := by
    simp only [map_add,add_mul]
    exact ((absolute F hz).of_norm.tsum_add (absolute G hz).of_norm)
  map_mul' F G := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (absolute F hz) (absolute G hz)]
    apply tsum_congr
    intro n
    rw [coeff_mul,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [map_mul,←Finset.mem_antidiagonal.mp hij,pow_add]
    ring

theorem disk_hasSum (F : (IntRing K)⟦X⟧) {z : K} (hz : ‖z‖<1) :
    HasSum (fun n => inc (coeff n F)*z^n) (evalDisk z hz F) := (absolute F hz).of_norm.hasSum

theorem eval_bound (F : (IntRing K)⟦X⟧) {z : K} (hz : ‖z‖<1) : ‖evalDisk z hz F‖≤1 :=
  norm_tsum_le_of_forall_le fun n => (term_bound F z n).trans (pow_le_one₀ (norm_nonneg _) hz.le)

@[simp] theorem eval_C (a : IntRing K) {z : K} (hz : ‖z‖<1) :
    evalDisk z hz (C a)=inc a := by
  change (∑' n, inc (coeff n (C a))*z^n)=_
  have e (n : ℕ) : inc (coeff n (C a))*z^n=(if n=0 then inc a else 0) := by
    by_cases h : n=0 <;> simp [coeff_C,h]
  simp only [e,(hasSum_ite_eq 0 (inc a)).tsum_eq]

@[simp] theorem eval_X {z : K} (hz : ‖z‖<1) : evalDisk z hz X=z := by
  change (∑' n, inc (coeff n X)*z^n)=_
  have e (n : ℕ) : inc (coeff n (X:(IntRing K)⟦X⟧))*z^n=(if n=1 then z else 0) := by
    by_cases h : n=1 <;> simp [coeff_X,h]
  simp only [e,(hasSum_ite_eq 1 z).tsum_eq]

theorem close_to_constant (F : (IntRing K)⟦X⟧) {z : K} (hz : ‖z‖<1) :
    ‖evalDisk z hz F-inc (constantCoeff F)‖≤‖z‖ := by
  obtain ⟨G,hG⟩ := (X_dvd_iff.mpr (show constantCoeff (F-C (constantCoeff F))=0 by simp))
  have eq := congrArg (evalDisk z hz) hG
  simp only [map_sub,eval_C,map_mul,eval_X] at eq
  rw [eq,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (eval_bound G hz)

variable [CharZero K]

omit [CompleteSpace K] in
private theorem int_two (two : ‖(2:K)‖=1) : IsUnit (2:IntRing K) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(2:K)⁻¹,show ‖(2:K)⁻¹‖≤1 by rw [norm_inv,two,inv_one]⟩,?_⟩
  exact Subtype.ext (mul_inv_cancel₀ (two_ne_zero : (2:K)≠0))

omit [CompleteSpace K] in
/-- Integral coefficients of the reciprocal square root with selected sign. -/
theorem integral_branch (F : (IntRing K)⟦X⟧) (hc : constantCoeff F=1) (two : ‖(2:K)‖=1) :
    ∃ B : (IntRing K)⟦X⟧, constantCoeff B=1 ∧ B^2*F=1 := by
  obtain ⟨g,h0,hs,_⟩ := reciprocal_branch (int_two two)
  let z := F-1
  have z0 : constantCoeff z=0 := by simp [z,hc]
  let h := substAlgHom (R:=IntRing K) (HasSubst.of_constantCoeff_zero' z0)
  refine ⟨h g,?_,?_⟩
  · rw [show h g=g.subst z by simp only [h,coe_substAlgHom],show constantCoeff (g.subst z)=constantCoeff g from constantCoeff_subst_of_constantCoeff_zero z0 g,h0]
  · have hX : h X=z := substAlgHom_X _
    simpa only [map_mul,map_pow,map_add,map_one,hX,z,add_sub_cancel] using congrArg h hs

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem same_branch {B G F : K⟦X⟧} (b0 : constantCoeff B=1) (g0 : constantCoeff G=1)
    (bh : B^2*F=1) (gh : G^2*F=1) : B=G := by
  have nz : F≠0 := by intro e; simp [e] at bh
  rcases eq_or_eq_neg_of_sq_eq_sq B G (mul_right_cancel₀ nz (bh.trans gh.symm)) with h|h
  · exact h
  · have e := congrArg constantCoeff h
    rw [b0,map_neg,g0] at e
    exact False.elim (two_ne_zero (α:=K) (by linear_combination e))

omit [CompleteSpace K] in
private theorem center_rescaled (c : K) (F : (IntRing K)⟦X⟧) (f0 : constantCoeff F=1)
    (fs : F^2*(1+X^2)=1) : centerFactor (c^2)=rescale c (map inc F) := by
  have c0 : constantCoeff (rescale c (map inc F))=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_map,coeff_zero_eq_constantCoeff_apply,f0]
    simp
  apply same_branch (center_spec _).1 c0 (center_spec _).2
  have eq := congrArg (fun f : (IntRing K)⟦X⟧ => rescale c (map inc f)) fs
  simp only [map_mul,map_pow,map_add,map_one,map_X,rescale_X,mul_pow] at eq
  rwa [map_pow]

private theorem center_sum (μ c v : K) (F : (IntRing K)⟦X⟧) (f0 : constantCoeff F=1)
    (fs : F^2*(1+X^2)=1) (small : ‖c*v‖<1) :
    seriesValue (chartParameter μ (c^2)) v = μ*v*evalDisk (c*v) small F := by
  let g := chartParameter μ (c^2)
  have e (n : ℕ) : coeff (n+1) g*v^(n+1) = μ*v*(inc (coeff n F)*(c*v)^n) := by
    rw [show g=C μ*(X^1*rescale c (map inc F)) by
      rw [pow_one,←center_rescaled c F f0 fs]; simp [g,chartParameter,mul_assoc],
      coeff_C_mul,coeff_X_pow_mul,coeff_rescale,coeff_map,pow_succ,mul_pow]
    ring
  apply HasSum.tsum_eq
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,pow_zero,mul_one,coeff_zero_eq_constantCoeff_apply,parameter_zero,sub_zero,g,e]
  exact (disk_hasSum F small).mul_left (μ*v)

private theorem center_value [IsAlgClosed K] (μ δ t : K) (two : ‖(2:K)‖=1)
    (smallδ : ‖δ‖<1) (bound : ‖t‖≤1) :
    ∃ h : K, seriesValue (chartParameter μ δ) t = μ*t*h ∧
      h^2*(1+δ*t^2)=1 ∧ ‖h-1‖<1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq δ (by decide : 0<2)
  have c1 : ‖c‖<1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 2≠0)).mp
    (by rwa [←norm_pow,hc])
  have small : ‖c*t‖<1 := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) bound).trans_lt c1
  obtain ⟨F,f0,fs⟩ := integral_branch (1+X^2 : (IntRing K)⟦X⟧) (by simp) two
  let h := evalDisk (c*t) small F
  have eq := congrArg (evalDisk (c*t) small) fs
  simp only [map_mul,map_add,map_pow,map_one,eval_X,mul_pow,hc] at eq
  exact ⟨h,hc ▸ center_sum μ c t F f0 fs small,eq,
    (by simpa only [f0,map_one,h] using (close_to_constant F small).trans_lt small)⟩

private theorem reciprocal_value (π s : K) (pp : ‖π‖≤1) (small : ‖s‖<1) (two : ‖(2:K)‖=1) :
    let B := goodReciprocal 1 π
    let b := seriesValue B s
    HasSum (fun n => coeff n B*s^n) b ∧ b^2*quintic 1 π 1 (s^2)=1 ∧ ‖b-1‖<1 := by
  let p : IntRing K := ⟨π,pp⟩
  let F := quintic (1:(IntRing K)⟦X⟧) (C p) 1 (X^2)
  obtain ⟨E,e0,es⟩ := integral_branch F (by simp [F,quintic]) two
  have m : map inc F=goodSquare 1 π := by
    simp [F,goodSquare,quintic,p,inc,map_ofNat]
    rfl
  have eq : map inc E=goodReciprocal 1 π := by
    apply same_branch _ (inverseRoot_spec _ (good_constant 1 π)).1 _ (inverseRoot_spec _ (good_constant 1 π)).2
    · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,e0,map_one]
    · simpa only [map_mul,map_pow,m,map_one] using congrArg (map inc) es
  have h := disk_hasSum E small
  have hs : seriesValue (goodReciprocal 1 π) s=evalDisk s small E := by
    simpa only [seriesValue,←eq,coeff_map] using h.tsum_eq
  dsimp only
  rw [hs]
  refine ⟨by simpa only [←eq,coeff_map] using h,?_,?_⟩
  · simpa only [F,quintic,map_add,map_mul,map_pow,map_ofNat,map_one,eval_C,eval_X,p,inc,
      Subring.coe_subtype] using congrArg (evalDisk s small) es
  · simpa only [e0,map_one] using (close_to_constant E small).trans_lt small

omit [CompleteSpace K] [CharZero K] in
private theorem near_bound {x : K} (h : ‖x-1‖<1) : ‖x‖≤1 := by
  have e := (norm_add_le_max (x-1) (1:K)).trans (max_le h.le norm_one.le)
  simpa using e

omit [CompleteSpace K] [CharZero K] in
private theorem near_mul {x y : K} (hx : ‖x-1‖<1) (hy : ‖y-1‖<1) : ‖x*y-1‖<1 := by
  rw [show x*y-1=x*(y-1)+(x-1) by ring]
  apply (norm_add_le_max ..).trans_lt (max_lt _ hx)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (near_bound hx)).trans_lt hy

omit [CompleteSpace K] [CharZero K] in
private theorem near_pow {x : K} (hx : ‖x-1‖<1) (n : ℕ) : ‖x^n-1‖<1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul ih hx

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
private theorem coordinate_square (π θ μ o d t h M : K)
    (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -d)
    (hs : h^2*(1+(o-θ)*t^2)=1) (hM : M^2=(1+o*t^2)^5+d*t^10) :
    quintic 1 π 1 ((μ*t*h)^2)=h^10*M^2 := by
  have e := quintic_change 1 π θ μ (by rwa [one_mul]) hm 1 (t^2*h^2)
  have center : 1+θ*(t^2*h^2)=h^2*(1+o*t^2) := by linear_combination -hs
  rw [show (μ*t*h)^2=μ^2*(t^2*h^2) by ring,e,center,mul_pow,
    show (θ*(t^2*h^2))^5=θ^5*t^10*h^10 by ring,ht,hM]
  ring

/-- The two evaluated series determine the signed affine point, including
at unit original parameters. All coordinates are in the same valued field. -/
theorem signed_coordinates [IsAlgClosed K] (π θ μ o d t M : K)
    (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -d) (mn : μ≠0) (tn : t≠0)
    (pp : ‖π‖≤1) (m1 : ‖μ‖<1) (δ1 : ‖o-θ‖<1) (bound : ‖t‖≤1)
    (two : ‖(2:K)‖=1) (hM : M^2=(1+o*t^2)^5+d*t^10) (signM : ‖M-1‖<1) :
    let s := seriesValue (chartParameter μ (o-θ)) t
    let b := seriesValue (goodReciprocal 1 π) s
    s≠0 ∧ ‖s‖<1 ∧ b≠0 ∧ ‖b-1‖<1 ∧
      HasSum (fun n => coeff n (goodReciprocal 1 π)*s^n) b ∧
      θ+μ^2*s⁻¹^2=o+t⁻¹^2 ∧ μ^5*(s^5*b)⁻¹=M/t^5 ∧
      ((s^5*b)⁻¹)^2=quintic 1 π (s⁻¹^2) 1 := by
  intro s b
  obtain ⟨h,he,hs,h1⟩ := center_value μ (o-θ) t two δ1 bound
  change s=μ*t*h at he
  have hn : h≠0 := by intro eq; simp [eq] at hs
  have sn : s≠0 := he ▸ mul_ne_zero (mul_ne_zero mn tn) hn
  have s1 : ‖s‖<1 := by
    rw [he,norm_mul,norm_mul]
    exact ((mul_le_of_le_one_right (by positivity) (near_bound h1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) bound)).trans_lt m1
  obtain ⟨sum,bs,b1⟩ := reciprocal_value π s pp s1 two
  change b^2*_ = 1 at bs
  change ‖b-1‖<1 at b1
  have bn : b≠0 := by intro e; simp [e] at bs
  have cs := coordinate_square π θ μ o d t h M hp hm ht hs hM
  rw [←he] at cs
  have sign : b*h^5*M=1 := by
    have sq : (b*h^5*M)^2=1 := by
      rw [show (b*h^5*M)^2=b^2*(h^10*M^2) by ring,←cs,bs]
    rcases sq_eq_one_iff.mp sq with e|e
    · exact e
    · have near := near_mul (near_mul b1 (near_pow h1 5)) signM
      rw [e,show (-1:K)-1= -(2:K) by ring,norm_neg,two] at near
      exact False.elim (lt_irrefl _ near)
  have xx : θ+μ^2*s⁻¹^2=o+t⁻¹^2 := by
    rw [he]
    field_simp [mn,tn,hn]
    linear_combination -hs
  have yy : μ^5*(s^5*b)⁻¹=M/t^5 := by
    rw [he]
    field_simp [mn,tn,hn,bn]
    linear_combination -sign
  refine ⟨sn,s1,bn,b1,sum,xx,yy,?_⟩
  have eq := affine_change 1 π θ μ d (by rwa [one_mul]) hm ht (s⁻¹^2)
  rw [xx] at eq
  have old : (o+t⁻¹^2)^5+d=(M/t^5)^2 := by
    field_simp [tn]
    linear_combination -hM
  apply mul_left_cancel₀ (pow_ne_zero 10 mn : μ^10≠0)
  calc
    _ = (μ^5*(s^5*b)⁻¹)^2 := by ring
    _ = μ^10*quintic 1 π (s⁻¹^2) 1 := by rw [yy,←old,eq]

section Octic
open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenOcticPrimitives SeventeenOcticJacobian
open SeventeenGoodModelEmbedding SeventeenChartClassAddition
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem div_sign {A L : Type*} [CommRing A] [NormedField L]
    (i : A →+* L) (ib : ∀ w, ‖i w‖≤1) (five : ‖(5:L)‖<1)
    {x : A} (d : (5:A) ∣ x-1) : ‖i x-1‖<1 := by
  obtain ⟨w,hw⟩ := d
  have e := congrArg i hw
  simp only [map_sub,map_one,map_mul,map_ofNat] at e
  rw [e,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ib w)).trans_lt five

private theorem signed_residue (t : R) : (5:R) ∣ SeventeenFiveCompletion.ordinate t-1 := by
  apply (residue_zero_iff _).mp
  rw [map_sub,map_one,(ordinate_spec t).2,sub_self]

private theorem octic_five : ‖(5:ℂ_[5])‖<1 := by
  rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 5,norm_algebraMap']
  have h : ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ := Padic.norm_p (p:=5)
  rw [h]
  norm_num

private theorem octic_sign (t : R) : ‖embedding (SeventeenFiveCompletion.ordinate t)-1‖<1 :=
  div_sign embedding bounded octic_five (signed_residue t)

private theorem two_norm : ‖(2:ℂ_[5])‖=1 := by
  rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 2,norm_algebraMap']
  exact (Padic.norm_natCast_eq_one_iff (p:=5) (n:=2)).mpr (by decide)

/-- At the exact signed parameter used in the integral formulas, evaluating
the good reciprocal gives the actual divisor class of the octic point. -/
def SignedPoints (π θ μ : ℂ_[5]) (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -modelConstant) : Prop :=
  ∀ t : R, t≠0 →
    let s := seriesValue (chartParameter μ (embedding origin-θ)) (embedding t)
    let B := goodReciprocal 1 π
    let b := seriesValue B s
    s≠0 ∧ ‖s‖<1 ∧ ‖b-1‖<1 ∧ HasSum (fun n => coeff n B*s^n) b ∧
    ∃ hc : ((s^5*b)⁻¹)^2=quintic 1 π (s⁻¹^2) 1,
      toModel (point t)=Additive.ofMul (goodPoint π θ μ modelConstant hp hm ht (s⁻¹^2) (s^5*b)⁻¹ hc)

theorem octic_signed_points (π θ μ : ℂ_[5]) (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -modelConstant)
    (mn : μ≠0) (pp : ‖π‖<1) (m1 : ‖μ‖<1) (δ1 : ‖embedding origin-θ‖<1) : SignedPoints π θ μ hp hm ht := by
  intro t nz
  have tn : embedding t≠0 := fun e => nz (embedding_injective (e.trans (map_zero embedding).symm))
  have eq := congrArg embedding (ordinate_spec t).1
  simp only [radicand,map_pow,map_add,map_one,map_mul] at eq
  obtain ⟨sn,s1,_bn,b1,sum,xx,yy,hc⟩ := signed_coordinates π θ μ _ modelConstant _ _ hp hm ht mn tn
    pp.le m1 δ1 (bounded t) two_norm eq (octic_sign t)
  refine ⟨sn,s1,b1,sum,hc,?_⟩
  rw [toModel_point nz]
  apply congrArg Additive.ofMul
  unfold goodPoint
  congr 1
  · exact xx.symm
  · exact yy.symm

/-- Generic integral identification for any fixed set of model constants.
The parameters produced by B260 meet exactly these hypotheses as well as
the hypotheses of `octic_signed_points`. -/
theorem integrals_at {L : Type*} [NormedField L] [CharZero L] [IsUltrametricDist L]
    [NormedAlgebra ℚ_[5] L] [CompleteSpace L] (i : R →+* L) (ci : Continuous i) (ib : ∀ v, ‖i v‖≤1)
    (π θ μ : L) (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -i (curveConstant five))
    (pp : ‖π‖<1) (m1 : ‖μ‖<1) (δ1 : ‖i origin-θ‖<1) : DiskIntegrals i π θ μ := by
  intro S G D I h0 hinv hs v
  exact octic_good_integrals i ci 1 π θ μ (by rwa [one_mul]) hm ht (by simp) pp.le m1 δ1
    S G h0 hinv hs D I v (ib v)
end Octic

end
end Proofs.Beal.SeventeenSignedGoodPoint
