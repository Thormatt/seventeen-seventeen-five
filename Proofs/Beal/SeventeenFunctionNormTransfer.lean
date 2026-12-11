module

public import Proofs.Beal.SeventeenSplitFunctionNorm
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Transfer of quintic function norms down a prime-to-five constant extension -/

@[expose] public section
namespace Proofs.Beal.SeventeenFunctionNormTransfer

open Polynomial SeventeenKummerNormSwap SeventeenSplitFunctionNorm
noncomputable section

section Transfer
variable {F : Type*} [Field F] {T : Type*} [Field T] [Algebra F T]

private def extension (a : F) : Quintic a →+* Quintic (algebraMap F T a) :=
  AdjoinRoot.map (algebraMap F T) _ _ (by simp)

private theorem extension_scalar (a c : F) :
    extension (T := T) a (algebraMap F _ c) = algebraMap T _ (algebraMap F T c) :=
  AdjoinRoot.map_of _ _ _ _ c

private theorem quintic_rank (a : F) : Module.finrank F (Quintic a) = 5 := by
  rw [show Module.finrank F (Quintic a) = _ from finrank_quotient_span_eq_natDegree,
    natDegree_X_pow_sub_C]

/-- If a base element becomes a norm after a prime-to-five extension, it is
already a norm in the original quintic field. The two towers have a common
top field, so transitivity gives a norm equal to the constant-degree power. -/
theorem descend (a f : F) (cop : (Module.finrank F T).Coprime 5)
    [Fact (Irreducible (X ^ 5 - C a))]
    [Fact (Irreducible (X ^ 5 - C (algebraMap F T a)))]
    (v : Quintic (algebraMap F T a)) (hv : Algebra.norm T v = algebraMap F T f) :
    ∃ w : Quintic a, Algebra.norm F w = f := by
  let M := Quintic (algebraMap F T a)
  let Q := Quintic a
  let : Algebra Q M := (extension (T := T) a).toAlgebra
  let : IsScalarTower F Q M := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    exact (extension_scalar (T := T) a c).symm
  let : FiniteDimensional F Q := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C a (by decide : 5 ≠ 0))).finite
  let n := Module.finrank F T
  let h : Q := Algebra.norm Q v
  have hnorm : Algebra.norm F h = f ^ n := by
    change Algebra.norm F (Algebra.norm Q v) = _
    rw [Algebra.norm_norm, ← Algebra.norm_norm (S := T), hv, Algebra.norm_algebraMap]
  by_cases hz : f = 0
  · exact ⟨0, hz ▸ Algebra.norm_zero⟩
  let N : Q →*₀ F := { Algebra.norm F with map_zero' := Algebra.norm_zero }
  let u := n.gcdA 5
  let t := n.gcdB 5
  have bez : (n : ℤ) * u + 5 * t = 1 := by
    have eq := Nat.gcd_eq_gcd_ab n 5
    rw [show n.gcd 5 = 1 from cop] at eq
    exact eq.symm
  refine ⟨h ^ u * (algebraMap F Q f) ^ t, ?_⟩
  change N (_ * _) = _
  rw [map_mul, map_zpow₀, map_zpow₀]
  change Algebra.norm F h ^ u * Algebra.norm F (algebraMap F Q f) ^ t = f
  rw [hnorm, Algebra.norm_algebraMap, quintic_rank a]
  rw [← zpow_natCast f n, ← zpow_mul, ← zpow_natCast f 5, ← zpow_mul, ← zpow_add₀ hz]
  change f ^ ((n : ℤ) * u + 5 * t) = f
  rw [bez, zpow_one]

end Transfer

section Constants
variable {k l : Type*} [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
open scoped RatFunc
attribute [local instance] Polynomial.algebra

private theorem polynomial_map (p : k[X]) :
    algebraMap (RatFunc k) (RatFunc l) (algebraMap k[X] (RatFunc k) p) =
      algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)) := by
  rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) (RatFunc l),
    IsScalarTower.algebraMap_apply k[X] l[X] (RatFunc l)]
  rfl

private theorem radicand_map (d : k) : algebraMap (RatFunc k) (RatFunc l) (radicand d) =
    radicand (algebraMap k l d) := by
  have eq := polynomial_map (l := l) (X^2-C d)
  simpa only [map_sub, map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_C,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C] using eq

/-- Transfer back to the original rational function field, using the actual
extension of constants. The degree of the rational-function extension equals
the degree of the extension of constants. -/
theorem descend_polynomial (d : k) (p : k[X]) (cop : (Module.finrank k l).Coprime 5)
    (up : HasNorm (algebraMap k l d) (algebraMap l[X] (RatFunc l) (p.map (algebraMap k l)))) :
    HasNorm d (algebraMap k[X] (RatFunc k) p) := by
  let := Fact.mk (radicand_irreducible d)
  have eq := radicand_map (l := l) d
  let : Fact (Irreducible (X^5 - C (algebraMap (RatFunc k) (RatFunc l) (radicand d)))) := by
    rw [eq]; exact ⟨radicand_irreducible _⟩
  have cop' : (Module.finrank (RatFunc k) (RatFunc l)).Coprime 5 := by
    rw [RatFunc.finrank_ratFunc_ratFunc]; exact cop
  unfold HasNorm at up
  rw [← eq, ← polynomial_map] at up
  obtain ⟨v, hv⟩ := up
  exact descend _ _ cop' v hv

open ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization SeventeenReducedCharacter
open SeventeenKummerEvaluation
open scoped nonZeroDivisors

local instance {A : Type*} [Field A] (d : A) : Module.Free A[X] (Cover d) :=
  Module.Free.of_basis (basis d).basis
local instance {A : Type*} [Field A] (d : A) : Module.Finite A[X] (Cover d) := (basis d).finite

/-- Once a branch point, the abscissa roots and the fifth-power evaluation are
available over a prime-to-five extension of constants, the monic generator of
the ordinate norm is a field norm over the original constants. -/
theorem descend_graph [CharZero l] (d : k) (e r : l) (hr : IsPrimitiveRoot r 5)
    (he : algebraMap k l d = e^2) (en : e ≠ 0) (cop : (Module.finrank k l).Coprime 5)
    [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover (e^2))]
    (u v : k[X]) (mon : u.Monic) (deg : u.natDegree ≤ 2) (cn : u.coeff 0 ≠ 0)
    (cv : u ∣ branchPolynomial (-d) - v ^ 2) (sp : (u.map (algebraMap k l)).Splits)
    (fifth : ∃ w : l, w^5 = value (u.map (algebraMap k l)) (v.map (algebraMap k l)) e) :
    ∃ p : k[X], p.Monic ∧ Ideal.relNorm k[X] (graph d u v) = Ideal.span {p} ∧
      HasNorm d (algebraMap k[X] (RatFunc k) p) := by
  classical
  let i := algebraMap k l
  let I := graphIdeal d u v
  let raw : k[X]⁰ := normGenerator I
  let p := normalize (raw : k[X])
  have monic : p.Monic := monic_normalize (nonZeroDivisors.coe_ne_zero raw)
  have span : Ideal.span {p} = Ideal.relNorm k[X] (graph d u v) :=
    (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (raw : k[X])).symm).trans
      (span_generator I)
  have mapped : u.map i ∣ branchPolynomial (-(e^2)) - (v.map i)^2 := by
    have c := map_dvd (mapRingHom i) cv
    simpa only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, branchPolynomial,
      Polynomial.map_X, Polynomial.map_neg, map_C, map_neg, he, i] using c
  obtain ⟨ideal, fnorm⟩ := split_graph_norm (u.map i) (v.map i) e r hr en (mon.map i) sp
    ((natDegree_map_le).trans deg) (by rw [coeff_map]; exact (map_ne_zero i).mpr cn) mapped fifth
  have eqspan : Ideal.span {p.map i} = Ideal.span {ordinatePoly (u.map i).roots (v.map i)} := by
    calc
      _ = (Ideal.span {p}).map (mapRingHom i) := by rw [Ideal.map_span, Set.image_singleton]; rfl
      _ = _ := by rw [span, ideal_norm_commutes i he, graph_map, ideal]
  have eqpoly : p.map i = ordinatePoly (u.map i).roots (v.map i) :=
    eq_of_monic_of_associated (monic.map i)
      (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C ((v.map i).eval a))
      (Ideal.span_singleton_eq_span_singleton.mp eqspan)
  refine ⟨p, monic, span.symm, descend_polynomial d p cop ?_⟩
  rw [he, eqpoly]
  exact fnorm

end Constants

/-- The splitting field of a degree-at-most-two polynomial has degree at most
two in characteristic zero, including for a repeated root. -/
private theorem splitting_rank {k : Type*} [Field k] [CharZero k] (u : k[X])
    (deg : u.natDegree ≤ 2) : Module.finrank k u.SplittingField ≤ 2 := by
  classical
  let L := u.SplittingField
  let : Fact ((u.map (algebraMap k L)).Splits) := ⟨SplittingField.splits u⟩
  let : IsGalois k L := { to_normal := Normal.of_isSplittingField u }
  have card := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective u L)
  have bound : Nat.card (u.rootSet L) ≤ 2 := (u.ncard_rootSet_le L).trans deg
  calc
    Module.finrank k L = Nat.card u.Gal := (IsGalois.card_aut_eq_finrank k L).symm
    _ ≤ Nat.card (Equiv.Perm (u.rootSet L)) := card
    _ = (Nat.card (u.rootSet L)).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
    _ ≤ 2 := (Nat.factorial_le bound).trans_eq (by decide)

section Global
open SeventeenCurveDescent SeventeenCurveLocalization SeventeenReducedCharacter
open SeventeenKummerEvaluation SeventeenConductorSupport ElevenAffineRing

local instance : Module.Free globalBase[X] (Cover globalD) := Module.Free.of_basis (basis globalD).basis
local instance : Module.Finite globalBase[X] (Cover globalD) := (basis globalD).finite

private theorem base_degree : (Module.finrank globalBase E).Coprime 5 := by
  have degree : Module.finrank ℚ E = 64 := (IsCyclotomicExtension.Rat.finrank 85 E).trans (by decide)
  have tower := Module.finrank_mul_finrank ℚ globalBase E
  rw [degree] at tower
  apply Nat.Coprime.of_dvd_left (show Module.finrank globalBase E ∣ 64 from
    ⟨Module.finrank ℚ globalBase, by rw [← tower, mul_comm]⟩)
  decide

/-- Every ramified global reduced pair with trivial evaluation has a monic
ordinate norm generator that is a field norm over the original fixed field. -/
theorem global_graph (u v : globalBase[X]) (mon : u.Monic) (deg : u.natDegree ≤ 2)
    (cv : u ∣ branchPolynomial (-globalD) - v ^ 2)
    (fifth : ∃ w : E, w^5 = value (u.map globalBase.subtype) (v.map globalBase.subtype)
      (branch .oddRamified)) :
    ∃ p : globalBase[X], p.Monic ∧ Ideal.relNorm globalBase[X] (graph globalD u v) = Ideal.span {p} ∧
      HasNorm globalD (algebraMap globalBase[X] (RatFunc globalBase) p) := by
  classical
  let U := u.map globalBase.subtype
  let L := U.SplittingField
  let i := algebraMap E L
  let : SMul globalBase L := Algebra.toSMul
  let : Module globalBase L := Algebra.toModule
  have comp : algebraMap globalBase L = i.comp globalBase.subtype :=
    IsScalarTower.algebraMap_eq globalBase E L
  let : FiniteDimensional globalBase E := Module.Finite.of_restrictScalars_finite ℚ globalBase E
  let : FiniteDimensional globalBase L := Module.Finite.trans E L
  let e := i (branch .oddRamified)
  have he : algebraMap globalBase L globalD = e^2 := map_pow i _ 2
  have dn : globalD ≠ 0 := fun hz => global_no_square 0 (by simp [hz])
  have en : e ≠ 0 := fun hz => (map_ne_zero (algebraMap globalBase L)).mpr dn
    (he.trans (by rw [hz, zero_pow (by decide : 2 ≠ 0)]))
  let : IsDedekindDomain (Cover (e^2)) := cover_dedekind (pow_ne_zero 2 en)
  have rank := splitting_rank U ((natDegree_map_le).trans deg)
  change Module.finrank E L ≤ 2 at rank
  have pos := Module.finrank_pos (R := E) (M := L)
  have cop : (Module.finrank globalBase L).Coprime 5 := by
    rw [← Module.finrank_mul_finrank globalBase E L, Nat.coprime_mul_iff_left]
    refine ⟨base_degree, ?_⟩
    rcases (show Module.finrank E L = 1 ∨ Module.finrank E L = 2 by omega) with h | h <;> rw [h] <;> decide
  have sp : (u.map (algebraMap globalBase L)).Splits := by
    rw [comp]
    simpa only [U, Polynomial.map_map] using SplittingField.splits U
  have lifted : ∃ w : L, w ^ 5 =
      value (u.map (algebraMap globalBase L)) (v.map (algebraMap globalBase L)) e := by
    obtain ⟨w, hw⟩ := fifth
    refine ⟨i w, ?_⟩
    rw [comp]
    simpa only [map_pow, value_map, Polynomial.map_map] using congrArg i hw
  have pr : IsPrimitiveRoot globalRoot 5 :=
    IsPrimitiveRoot.of_map_of_injective (f := baseMap) (globalRoot_map ▸ SeventeenLocalBranchField.root_primitive)
      baseMap.injective
  exact descend_graph globalD e _ (pr.map_of_injective (algebraMap globalBase L).injective)
    he en cop u v mon deg (constant_ne_zero global_no_square (by simpa [branchPolynomial] using cv)) cv sp lifted

end Global
end
end Proofs.Beal.SeventeenFunctionNormTransfer
