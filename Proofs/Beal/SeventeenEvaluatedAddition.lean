module

public import Proofs.Beal.SeventeenIntegratedAddition
import Mathlib.Tactic

/-! # Numerical primitive and class transport throughout the open good disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvaluatedAddition

open PowerSeries SeventeenIntegratedAddition SeventeenOrdinaryPrimitives SeventeenSignedGoodPoint
open SeventeenMovingChart SeventeenAbelDiskPullback SeventeenReductionCharts SeventeenDiskEvaluation
open SeventeenChartClassAddition SeventeenCurveDescent
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K]

omit [CharZero K] in
/-- A zero-centered integral displacement can be substituted under the sum
of an ordinary primitive at every parameter in the open disk. -/
theorem arc_sum (A w : (IntRing K)⟦X⟧) (z : constantCoeff w=0) (t : K) (ht : ‖t‖<1) :
    HasSum (fun k => coeff k (arc inc A w)*t^k) (primitive A (evalDisk t ht w)) := by
  let f := integral (map inc A)
  obtain ⟨γ,hγ⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0<3)
  let b := ‖γ‖
  have b0 : 0≤b := norm_nonneg _
  have b1 : b<1 := (pow_lt_one_iff_of_nonneg b0 (by decide : 3≠0)).mp (by change ‖γ‖^3<1; rwa [←norm_pow,hγ])
  have b3 : b^3=‖t‖ := by change ‖γ‖^3=‖t‖; rw [←norm_pow,hγ]
  have bounded := (primitive_sum A b1).summable.tendsto_atTop_zero.norm.bddAbove_range
  obtain ⟨M,hM⟩ := bounded
  have bound (n : ℕ) : ‖coeff n f‖*b^n≤M := by
    have e := hM (Set.mem_range_self n)
    simpa only [norm_mul,norm_pow] using e
  let term (n k : ℕ) := coeff n f*(inc (coeff k (w^n))*t^k)
  have vanish (n k : ℕ) (h : k<n) : coeff k (w^n)=0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) n) k h
  have m0 : 0≤M := (mul_nonneg (norm_nonneg _) (pow_nonneg b0 0)).trans (bound 0)
  have geom := summable_geometric_of_lt_one b0 b1
  have both : Summable (Function.uncurry term) := by
    apply Summable.of_norm_bounded ((geom.mul_left M).mul_of_nonneg geom
      (fun n => mul_nonneg m0 (pow_nonneg b0 n)) (pow_nonneg b0))
    rintro ⟨n,k⟩
    change ‖term n k‖≤(M*b^n)*b^k
    by_cases h : k<n
    · simp only [term,vanish n k h,map_zero,zero_mul,mul_zero,norm_zero]
      positivity
    · have r : ‖inc (coeff k (w^n))‖≤1 := (coeff k (w^n)).property
      simp only [term,norm_mul,norm_pow,←b3]
      calc
        _ ≤ ‖coeff n f‖*(b^3)^k := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (by positivity) r) (norm_nonneg _)
        _ ≤ ‖coeff n f‖*b^(n+(n+k)) := by
          rw [←pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one b0 b1.le (by omega)) (norm_nonneg _)
        _ ≤ _ := by
          rw [pow_add,pow_add,←mul_assoc, mul_assoc M]
          exact mul_le_mul_of_nonneg_right (bound n) (by positivity)
  have row (n : ℕ) : HasSum (term n) (coeff n f*(evalDisk t ht w)^n) := by
    simpa only [term,map_pow] using (disk_hasSum (w^n) ht).mul_left (coeff n f)
  have hz : constantCoeff (map inc w)=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,z,map_zero]
  have subst := HasSubst.of_constantCoeff_zero' hz
  have mapped_coeff (n k : ℕ) : inc (coeff k (w^n))=coeff k ((map inc w)^n) := by
    rw [←map_pow,coeff_map]
  have col (k : ℕ) : (∑' n, term n k)=coeff k (arc inc A w)*t^k := by
    simp only [term,mapped_coeff,←mul_assoc,tsum_mul_right,arc,coeff_subst' subst]
    congr 1
    simpa only [f,smul_eq_mul] using tsum_eq_finsum (L:=SummationFilter.unconditional ℕ) (coeff_subst_finite' subst f k)
  have small : ‖evalDisk t ht w‖<1 := by
    simpa only [z,map_zero,sub_zero] using (close_to_constant w ht).trans_lt ht
  have total := (both.hasSum.prod_fiberwise row).unique (primitive_sum A small)
  have columns := both.prod_symm.hasSum.prod_fiberwise (fun k => (both.prod_symm.prod_factor k).hasSum)
  have swap := (Equiv.prodComm ℕ ℕ).tsum_eq (Function.uncurry term)
  change HasSum (fun k => ∑' n, term n k) (∑' j, Function.uncurry term ((Equiv.prodComm ℕ ℕ) j)) at columns
  simpa only [col,swap,total] using columns

/-- Sum at an ordinary pair, expressed in its two fixed signed branches. -/
def evaluatedSum {p : IntRing K} (F : Frame p) (P : Pair (C p)) (m : ℕ) (t : K) (ht : ‖t‖<1) :=
  primitive ((C F.q₁+X)^m*F.first.density) (evalDisk t ht (offset F.q₁ P.x₁))+
  primitive ((C F.q₂+X)^m*F.second.density) (evalDisk t ht (offset F.q₂ P.x₂))

omit [CharZero K] in
theorem disk_sum {p : IntRing K} (F : Frame p) (P : Pair (C p)) (c : Centered F P) (m : ℕ)
    (t : K) (ht : ‖t‖<1) :
    HasSum (fun k => coeff k (diskSum F inc P m)*t^k) (evaluatedSum F P m t ht) := by
  have z₁ : constantCoeff (offset F.q₁ P.x₁)=0 := by simp [offset,c.x₁]
  have z₂ : constantCoeff (offset F.q₂ P.x₂)=0 := by simp [offset,c.x₂]
  simpa only [diskSum,map_add,add_mul,evaluatedSum] using
    (arc_sum ((C F.q₁+X)^m*F.first.density) _ z₁ t ht).add
      (arc_sum ((C F.q₂+X)^m*F.second.density) _ z₂ t ht)

/-- The normalization used on the original octic disk. The two relevant
powers of the infinity coordinate are 2 and 0. -/
def goodValue (p : K) (r : ℕ) (v : K) :=
  seriesValue (integral (X^r*goodReciprocal 1 p)) v

omit [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K] in
theorem infinity_value {p : IntRing K} (H : InfinityBranch p) (r : ℕ) (v : K) :
    primitive (X^r*H.density) v=goodValue (inc p) r v := by
  unfold primitive goodValue
  rw [map_mul,map_pow,map_X,H.map_density]

omit [CharZero K] in
theorem numerical_transfer {p : IntRing K} (F : Frame p) (P Q : Pair (C p))
    (a : Centered F P) (b : Centered F Q) (s A : (IntRing K)⟦X⟧) (z : constantCoeff s=0)
    (m : ℕ) (e : diskSum F inc Q m=diskSum F inc P m-arc inc A s) (t : K) (ht : ‖t‖<1) :
    evaluatedSum F Q m t ht=evaluatedSum F P m t ht-primitive A (evalDisk t ht s) := by
  apply (disk_sum F Q b m t ht).unique
  simpa only [e,map_sub,sub_mul] using (disk_sum F P a m t ht).sub (arc_sum A s z t ht)

/-- One moving addition, simultaneously at every point of the open good disk.
When its infinity parameter is nonzero the constructed fiber records the five
signed points and the factorization required for divisor addition. -/
theorem evaluated_addition {p : IntRing K} (F : Frame p) (H : InfinityBranch p)
    (P : Pair (C p)) (cent : Centered F P) (s : (IntRing K)⟦X⟧) (z : constantCoeff s=0) (nz : s≠0) :
    ∃ (Q : Pair (C p)) (S : (IntRing K)⟦X⟧), Centered F Q ∧ constantCoeff S=1 ∧
      S*H.density.subst s=1 ∧
      ∀ (t : K) (ht : ‖t‖<1), let e := evalDisk t ht
        (e s≠0 → Nonempty (Fiber (inc p) (nodes e P Q s) (values e P Q s S))) ∧
        evaluatedSum F Q 0 t ht=evaluatedSum F P 0 t ht-goodValue (inc p) 2 (e s) ∧
        evaluatedSum F Q 1 t ht=evaluatedSum F P 1 t ht-goodValue (inc p) 0 (e s) := by
  obtain ⟨Q,S,next,qc,ss,on,inv,⟨T⟩,integrals⟩ := integrated_addition (K:=K) F H P cent s z nz
  have unit {a b : IntRing K} (B : Branch p a b) : IsUnit (2*b) := by
    have r := congrArg constantCoeff B.reciprocal
    simp only [map_mul,map_ofNat,map_one,B.center] at r
    exact isUnit_iff_exists_inv.mpr ⟨_,r⟩
  refine ⟨Q,S,qc,ss,inv,fun t ht => ?_⟩
  dsimp only
  refine ⟨fun ne => ?_,?_,?_⟩
  · simpa only [eval_C] using T.fiber next z ss on (cent.y₁ ▸ unit F.first)
      (cent.y₂ ▸ unit F.second) (evalDisk t ht) ne
  · simpa only [infinity_value] using numerical_transfer F P Q cent qc s _ z 0 (integrals inc).1 t ht
  · have h := numerical_transfer F P Q cent qc s _ z 1 (integrals inc).2 t ht
    rwa [←infinity_value H 0,pow_zero,one_mul]

section Classes
variable {k : Type*} [Field k] [CharZero k] {d p : k} [IsDedekindDomain (Curve d)] [IsDedekindDomain (Cover d)]

/-- The same signed fiber giving the primitive transport supplies the actual
three-to-two ideal class identity. -/
theorem class_transport (dn : d≠0) (θ μ : k) (hp : p^4=5) (hm : μ^2=θ*p) (ht : θ^5= -d)
    (mn : μ≠0) {x y : Fin 5 → k} (F : Fiber p x y) :
    let pos := fun j => goodPoint p θ μ d hp hm ht (x j) (y j) (F.onCurve j)
    let neg := fun j => goodPoint p θ μ d hp hm ht (x j) (-(y j)) (by rw [neg_sq,F.onCurve j])
    pos 0*pos 1*pos 2=neg 3*neg 4 := by
  have e := chart_addition dn p θ μ hp hm ht mn x F.injective F.poly F.degree
    (fun j => (F.value j) ▸ F.onCurve j)
  simpa only [F.value] using e

end Classes

omit [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K] in
/-- Assemble the ordinary frame and the integral infinity branch for the
same good model. The B265 theorem supplies the displayed two branches over ℂ₅. -/
theorem frame_of_branches (p : IntRing K) (two : ‖(2:K)‖=1)
    (br : ∃ y z : IntRing K, ∃ B : Branch p 2 y, ∃ D : Branch p 3 z,
      Set.InjOn (chart 2 3 B.density D.density) {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4}) :
    ∃ (F : Frame p) (_H : InfinityBranch p),
      Set.InjOn (chart F.q₁ F.q₂ F.first.density F.second.density)
        {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4} := by
  obtain ⟨y,z,B,C',inj⟩ := br
  obtain ⟨H,cc,sq⟩ := integral_branch (quintic 1 (C p) 1 (X^2)) (by simp [quintic]) two
  have sep : IsUnit ((2:IntRing K)-3) := by
    rw [show (2:IntRing K)-3= -1 by ring]; exact isUnit_one.neg
  exact ⟨⟨2,y,3,z,B,C',sep⟩,⟨H,cc,sq⟩,inj⟩


end
end Proofs.Beal.SeventeenEvaluatedAddition
