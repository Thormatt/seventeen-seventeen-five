module

public import Proofs.Beal.SeventeenFunctionNormTransfer
public import Proofs.Beal.SeventeenCyclicIdealLift
public import Mathlib.RingTheory.Localization.NormTrace

/-! # Unconditional global isogeny lifting for the ramified exponent-17 argument -/

@[expose] public section
namespace Proofs.Beal.SeventeenGlobalIsogenyLift

open Polynomial SeventeenCurveDescent SeventeenCurveLocalization SeventeenKummerNormSwap
open SeventeenSplitFunctionNorm SeventeenFunctionNormTransfer
open scoped RatFunc nonZeroDivisors
noncomputable section

section Fractions
variable {k : Type*} [Field k] (d : k)
local instance : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance : Module.Finite k[X] (Cover d) := (basis d).finite
variable [IsDedekindDomain (Cover d)]
local notation "M" => FractionRing (Cover d)
local notation "F" => RatFunc k

theorem fraction_rank : Module.finrank F M = 5 := by
  rw [IsFractionRing.finrank_eq k[X] F (Cover d) M,
    Module.finrank_eq_card_basis (fiveBasis d), Fintype.card_fin]

theorem branch_in_fraction :
    algebraMap F M (radicand d) = algebraMap (Cover d) M (algebraMap k[X] _ (branchPoly d)) := by
  have h : radicand d = algebraMap k[X] F (branchPoly d) := by
    simp only [radicand, branchPoly, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The field obtained by adjoining the fifth root to the rational function
field is precisely the fraction field of the affine cover. -/
def functionFieldEquiv : Quintic (radicand d) ≃ₐ[F] M := by
  let := Fact.mk (radicand_irreducible d)
  let R := Quintic (radicand d)
  let i := algebraMap (Cover d) M
  let H : R →ₐ[F] M := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (i (x d)) (by
    change aeval (i (x d)) (X^5 - C (radicand d)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, x_fifth, branch_in_fraction, sub_self])
  have rank : Module.finrank F R = Module.finrank F M := by
    rw [fraction_rank, show Module.finrank F R = _ from finrank_quotient_span_eq_natDegree,
      natDegree_X_pow_sub_C]
  let : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [fraction_rank]; decide)
  exact AlgEquiv.ofBijective H ⟨H.injective,
    (LinearEquiv.ofInjectiveOfFinrankEq H.toLinearMap H.injective rank).surjective⟩

private theorem norm_integral (a : Cover d) :
    Algebra.norm F (algebraMap (Cover d) M a) = algebraMap k[X] F (Algebra.norm k[X] a) := by
  exact Algebra.norm_localization k[X] k[X]⁰ a

/-- Clear the two affine denominators in the equation of field norms. -/
theorem clear_norm (p : k[X]) (hp : p ≠ 0) (witness : HasNorm d (algebraMap k[X] F p)) :
    ∃ a b : Cover d, a ≠ 0 ∧ b ≠ 0 ∧ p * Algebra.norm k[X] b = Algebra.norm k[X] a := by
  obtain ⟨w, hw⟩ := witness
  let E := functionFieldEquiv d
  let i := algebraMap (Cover d) M
  have eq : Algebra.norm F (E w) = algebraMap k[X] F p := (Algebra.norm_eq_of_algEquiv E w).trans hw
  obtain ⟨a, b, bn, ab⟩ := IsFractionRing.div_surjective (Cover d) (E w)
  have nb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp bn
  have ib : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr nb
  have id : i a = E w * i b := (div_eq_iff ib).mp ab
  have norm := congrArg (Algebra.norm F) id
  rw [map_mul, eq, norm_integral d, norm_integral d, ← map_mul] at norm
  have prod := (RatFunc.algebraMap_injective k) norm.symm
  refine ⟨a, b, ?_, nb, prod⟩
  rintro rfl
  rw [Algebra.norm_zero] at prod
  exact mul_ne_zero hp (Algebra.norm_ne_zero_iff.mpr nb) prod

end Fractions

open SeventeenOcticJacobian SeventeenFunctionNormTransfer SeventeenCyclicIdealLift
open SeventeenCurveDescent SeventeenReducedCharacter

/-- The exact field hypothesis of the global ideal lift now has a proof. -/
theorem function_norm : FunctionNorm := by
  intro u v mon deg _ cv fifth
  obtain ⟨p, hm, span, h⟩ := global_graph u v mon deg cv fifth
  obtain ⟨a,b,an,bn,eq⟩ := clear_norm globalD p hm.ne_zero h
  exact ⟨a,b,an,bn, by rw [span, Ideal.span_singleton_mul_span_singleton, eq]⟩

/-- A global class with trivial ordinary descent character lifts through the
difference of identity and geometric rotation on the actual global group. -/
theorem global_lift (P : GlobalGroup) (triv : globalCharacter P.toMul = 1) :
    ∃ Q : GlobalGroup, Q - globalRotate Q = P :=
  SeventeenCyclicIdealLift.global_lift function_norm P triv

/-- The evaluation and lifting requirements for the global group are both discharged. -/
theorem global_input : GlobalInput := globalInputOfLift global_lift

theorem ramified_odd_excluded {W : Type*} {oct : TopologicalSpace OcticGroup}
    [@CompactSpace OcticGroup oct] [AddCommGroup W] [TopologicalSpace W] [T2Space W]
    (logarithm : LogarithmInput W oct)
    (stick : SeventeenStickelberger.StickelbergerRelation)
    (realNorm : SeventeenStickelberger.RealNormRelation) {a b c : ℤ}
    (nz : a*b*c ≠ 0) (prim : (a.gcd b : ℤ).gcd c = 1)
    (ram : 17 ∣ a+b) (odd : ¬2 ∣ a*b) : a^17+b^17 ≠ c^5 :=
  SeventeenOcticJacobian.ramified_odd_excluded global_input logarithm stick realNorm nz prim ram odd

end
end Proofs.Beal.SeventeenGlobalIsogenyLift
