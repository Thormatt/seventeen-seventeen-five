module

public import Proofs.Beal.SeventeenEvenGlobalLift
import all Proofs.Beal.SeventeenOcticJacobian
import all Proofs.Beal.SeventeenLocalInterpolation
import Mathlib.Tactic

/-! # Repeated descent and the two remaining inputs for the even branch -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenIteratedDescent
open Polynomial ElevenMumfordReduce ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization SeventeenLocalBranchField
open SeventeenRotationKernel SeventeenCyclicIdealLift SeventeenEvenLocalization SeventeenEvenGlobalLift
open SeventeenUnitDetection SeventeenRamifiedGlobalStep SeventeenEvenDiskDifference
open SeventeenEvenDiskRelations SeventeenFiveCompletion SeventeenDiskRelations
open scoped nonZeroDivisors
noncomputable section

private theorem lnz : localParam≠0 := fun h => local_nonsquare 0 (by simp [h])
local instance : IsDedekindDomain (Curve localParam) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr lnz)

private theorem fixed (P : ClassGroup (Cover localParam))
    (fix : rotateClass root root_primitive.pow_eq_one P=P) : P=1 := by
  let e := ClassGroup.mulEquiv (curveEquiv localParam).symm
  obtain ⟨u,v,mon,deg,_,cu,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass localParam u v := e.symm_apply_eq.mp rep
  rw [pp,rotate_pair] at fix
  let s := substitute root u
  have hn := root_primitive.ne_zero (by decide : 5≠0)
  have sd : s.natDegree=u.natDegree := by rw [show s=u.comp (C root*X) from rfl,natDegree_comp,
    natDegree_C_mul_X _ hn,mul_one]
  have sn : s≠0 := fun h => mon.ne_zero ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hn)).mp h)
  have cv : u∣branchPolynomial (-localParam)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cu
  have ce : (branchPolynomial (-localParam)).comp (C root*X)=branchPolynomial (-localParam) := by
    simp only [branchPolynomial,sub_comp,pow_comp,X_comp,C_comp,mul_pow,←map_pow,root_primitive.pow_eq_one,
      map_one,one_mul]
  have cs := map_dvd (compRingHom (C root*X)) cv
  simp only [coe_compRingHom_apply,sub_comp,pow_comp,ce] at cs
  obtain ⟨coef,hcoef⟩ := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr lnz))
    two_ne_zero mon.ne_zero sn deg (sd ▸ deg) cv cs (e.injective fix.symm)
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp coef.isUnit
  rw [←ha] at hcoef
  have c0 := SeventeenKummerEvaluation.constant_ne_zero local_nonsquare (by simpa [branchPolynomial] using cv)
  rw [coeff_zero_eq_eval_zero] at c0
  have hz := congrArg (eval 0) hcoef
  change _=(u.comp (C root*X)).eval 0 at hz
  simp only [eval_comp,eval_mul,eval_C,eval_X,mul_zero] at hz
  have a1 : a=1 := mul_left_cancel₀ c0 (hz.trans (mul_one _).symm)
  have lc := congrArg leadingCoeff hcoef
  change _=(u.comp (C root*X)).leadingCoeff at lc
  rw [leadingCoeff_mul,mon.leadingCoeff,one_mul,leadingCoeff_C,leadingCoeff_comp (by rw [natDegree_C_mul_X _ hn]; decide),
    mon.leadingCoeff,one_mul,leadingCoeff_C_mul_X,a1] at lc
  have h5 := root_primitive.dvd_of_pow_eq_one _ lc.symm
  have u1 := mon.natDegree_eq_zero.mp (show u.natDegree=0 by omega)
  rw [pp,u1,pairClass,SeventeenOcticJacobian.pair_one,map_one]

def step (P : Local) := P-turnL P
theorem step_injective : Function.Injective step := by
  intro p q eq
  have same : rotateClass root root_primitive.pow_eq_one (p.toMul/q.toMul)=p.toMul/q.toMul := by
    rw [_root_.map_div]
    exact (div_eq_div_iff_div_eq_div.mp (congrArg Additive.toMul eq)).symm
  exact Additive.toMul.injective (div_eq_one.mp (fixed _ same))

private theorem orbit (x : Local) :
    x+turnL x+turnL (turnL x)+turnL (turnL (turnL x))+turnL (turnL (turnL (turnL x)))=0 := by
  let v := x+turnL x+turnL (turnL x)+turnL (turnL (turnL x))+turnL (turnL (turnL (turnL x)))
  have h : turnL (turnL (turnL (turnL (turnL x))))=x :=
    class_period localParam root root_primitive x.toMul
  have invariant : turnL v=v := by simp only [v,map_add,h]; abel
  exact Additive.toMul.injective (fixed v.toMul (congrArg Additive.toMul invariant))

private theorem fourth (x : Local) : step (step (step (step x)))=
    -turnL (5 • x)+turnL (turnL (5 • x))-turnL (turnL (turnL (5 • x))) := by
  simp only [step,map_sub,map_nsmul]
  linear_combination (norm := abel) orbit x

theorem five_injective : Function.Injective (fun p : Local => (5:ℕ) • p) := by
  intro x y eq
  change (5:ℕ) • x=(5:ℕ) • y at eq
  apply step_injective
  apply step_injective
  apply step_injective
  apply step_injective
  rw [fourth,fourth,eq]

def trace := traceClass.comp charL.toAdditive

theorem trace_divisor (z : DiskSums) : trace (SeventeenEvenLocalization.divisor z)=readings z := by
  have fixedOrd (t : R) : conjugateClass (SeventeenEvenLocalCharacter.ordinary t)=SeventeenEvenLocalCharacter.ordinary t := by
    apply congrArg (fun v : SeventeenLocalUnitReduction.Lˣ => SeventeenLocalCurveCharacter.unitClass v)
    exact Units.ext (conjugate.commutes (algebraMap SeventeenLocalFifthRoot.A SeventeenLocalFifthRoot.H
      (SeventeenEvenLocalCharacter.factor false t:SeventeenLocalFifthRoot.A)))
  have fixedSum : conjugateClass.comp readings=readings := by
    apply FreeAbelianGroup.lift_ext (β:=LocalClasses)
    intro t
    simpa only [AddMonoidHom.comp_apply,readings,FreeAbelianGroup.lift_apply_of] using fixedOrd t
  change traceClass (charL.toAdditive (SeventeenEvenLocalization.divisor z))=_
  rw [divisor_character]
  change (3:ℕ) • (readings z+conjugateClass (readings z))=_
  rw [show conjugateClass (readings z)=readings z from DFunLike.congr_fun fixedSum z]
  calc
    _ = (5:ℕ) • readings z+readings z := by abel
    _ = _ := by rw [SeventeenLocalDivisionPoint.exponent]; exact _root_.zero_add (readings z)

/-- The localization image is closed under division by every power of five,
under precisely the conductor-85 ideal-class hypothesis. -/
theorem global_saturated (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    (m : ℕ) (q : Local) (global : (5^m:ℕ) • q∈Set.range loc) : q∈Set.range loc := by
  have lift (x : Local) (hx : step x∈Set.range loc) : x∈Set.range loc := by
    obtain ⟨p,hp⟩ := hx
    let u : Additive unitClasses := Additive.ofMul ⟨charG p.toMul,SeventeenEvenGlobalLift.global_mem classes p⟩
    have det : restrictClasses u=0 := by
      rw [←show charL.toAdditive (loc p)=restrictClasses u from character_loc p,hp]
      exact SeventeenEvenGlobalLift.local_kernel x
    have trivial := restrictClasses_injective (det.trans restrictClasses.map_zero.symm)
    have zero : charG p.toMul=1 := congrArg (fun t : Additive unitClasses => t.toMul.val) trivial
    obtain ⟨w,hw⟩ := SeventeenEvenGlobalLift.global_lift p zero
    refine ⟨w,step_injective ?_⟩
    change loc w-turnL (loc w)=step x
    rw [←loc_turn,←map_sub,hw,hp]
  induction m generalizing q with
  | zero => simpa only [pow_zero,one_smul] using global
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih ((5:ℕ) • q) (by simpa only [pow_succ,mul_smul] using global)
    apply lift q
    apply lift (step q)
    apply lift (step (step q))
    apply lift (step (step (step q)))
    rw [fourth,←hp]
    exact ⟨-turnG p+turnG (turnG p)-turnG (turnG (turnG p)),by simp only [map_sub,map_add,map_neg,loc_turn]⟩

theorem trace_zero (classes : SeventeenClassCriterion.NoInvertedFiveTorsion) (m : ℕ) (q : Local)
    (global : (5^m:ℕ) • q∈Set.range loc) : trace q=0 := by
  obtain ⟨p,rfl⟩ := global_saturated classes m q global
  let u : Additive unitClasses := Additive.ofMul ⟨charG p.toMul,SeventeenEvenGlobalLift.global_mem classes p⟩
  exact (congrArg traceClass (show charL.toAdditive (loc p)=restrictClasses u from character_loc p)).trans
    (trace_restricted u)

/-- The local geometric condition is stated for arbitrary finite integer
combinations and the original normalized primitives of the even curve. -/
def TorsionComparison : Prop :=
  ∀ (P : Primitives) (z : DiskSums), integrals P.D P.I z=0 → IsOfFinAddOrder (SeventeenEvenLocalization.divisor z)

theorem even_excluded (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    (compare : TorsionComparison) {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (even : (2:ℤ)∣a*b) : a^17+b^17≠c^5 := by
  intro eqn
  obtain ⟨P,u,n,m,w,ep,T,U,z,_,sum,_,_,ht,hu,_,_,hc,eq⟩ := forced_sum nz prim eqn even
  have nu : u≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at sum
    have bneg : b= -a := by omega
    rw [bneg] at eqn
    have zc : c^5=0 := eqn.symm.trans (by ring)
    exact nz (by rw [eq_zero_of_pow_eq_zero zc,mul_zero])
  let D := FreeAbelianGroup.of T-FreeAbelianGroup.of U
  let Q := SeventeenEvenLocalization.divisor z
  let A := SeventeenEvenLocalization.divisor D
  have finite : IsOfFinAddOrder (A-(5^m:ℕ) • Q) := by
    have h := compare P (D-(5^m:ℕ) • z) (by rw [map_sub,map_nsmul,eq,sub_self])
    simpa only [A,Q,map_sub,map_nsmul] using h
  obtain ⟨y,hy,hc'⟩ := SeventeenDivision.correct_torsion (L:=Local) (V:=LocalClasses) trace SeventeenLocalDivisionPoint.exponent
    (p:=A) (q:=Q) (m:=m)
    (SeventeenLocalInterpolation.order_prime_to_five five_injective finite) (addOrderOf_nsmul_eq_zero _)
  have range : (5^m:ℕ) • y∈Set.range loc := by
    rw [hy]
    change SeventeenEvenLocalization.divisor (FreeAbelianGroup.of T-FreeAbelianGroup.of U)∈_
    rw [map_sub]
    simpa only [SeventeenEvenLocalization.divisor,FreeAbelianGroup.lift_apply_of] using global_difference ep sum nu ht hu
  exact hc ((trace_divisor z).symm.trans (hc'.symm.trans (trace_zero classes m y range)))

end
end Proofs.Beal.SeventeenEvenIteratedDescent
