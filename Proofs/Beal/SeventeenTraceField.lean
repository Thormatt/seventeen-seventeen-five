module

public import Proofs.Beal.SeventeenUnitSieve
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! # The actual degree-eight field for the exponent-17 descent

The B184 polynomial is the minimal polynomial of the integral real trace.
Translation by 2 gives a monic polynomial Eisenstein at 17.
-/

@[expose] public section

namespace Proofs.Beal.SeventeenTraceField

open NumberField Polynomial SeventeenUnitSieve

abbrev C17 := CyclotomicField 17 ℚ
abbrev K := ↥(maximalRealSubfield C17)

private instance : NeZero ((17 : ℕ) : ℚ) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
instance : IsCyclotomicExtension {17} ℚ C17 := CyclotomicField.isCyclotomicExtension 17 ℚ
instance : IsCMField C17 := IsCyclotomicExtension.Rat.isCMField C17 (S := {17}) ⟨17, rfl, by decide⟩

theorem degree_real : Module.finrank ℚ K = 8 := by
  have h := Module.finrank_mul_finrank ℚ K C17
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K C17, IsCyclotomicExtension.Rat.finrank 17 C17,
    Nat.totient_prime (by decide)] at h
  omega

noncomputable abbrev zeta := IsCyclotomicExtension.zeta 17 ℚ C17
theorem primitive : IsPrimitiveRoot zeta 17 := IsCyclotomicExtension.zeta_spec 17 ℚ C17

noncomputable def realTrace : K :=
  ⟨zeta + zeta⁻¹, by
    intro φ
    have h : (φ zeta)^17 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
    have hc : star (φ zeta) = (φ zeta)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))).symm
    rw [map_add, map_inv₀, star_add, star_inv₀, hc, inv_inv, add_comm]⟩

noncomputable def integralTrace : 𝓞 K :=
  ⟨realTrace, isIntegral_algebraMap_iff (B := C17) |>.mp
    (show IsIntegral ℤ (zeta + zeta⁻¹) from
      (primitive.isIntegral (by decide)).add (primitive.inv.isIntegral (by decide)))⟩

theorem root_relation {F : Type*} [Field F] {z : F} (h : IsPrimitiveRoot z 17) :
    traceRelation (z+z⁻¹) = 0 := by
  have hn := h.ne_zero (by decide)
  have id : (z-1)*z^8*traceRelation (z+z⁻¹) = z^17-1 := by
    unfold traceRelation
    field_simp
    ring
  rw [h.pow_eq_one, sub_self] at id
  exact (mul_eq_zero.mp id).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (h.ne_one (by decide))) (pow_ne_zero _ hn))

theorem trace_is_root : traceRelation integralTrace = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact root_relation primitive

theorem discr_le : (discr K).natAbs ≤ 17^7 := by
  have hfull : (discr C17).natAbs = 17^15 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 17 C17]
    norm_num
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) C17 (𝓞 C17)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, hfull] at h
  have hs : (discr K).natAbs^2 ∣ 17^15 := h ▸ dvd_mul_left _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (p := 17) (by decide)).mp
    ((dvd_pow_self (discr K).natAbs (by decide : 2 ≠ 0)).trans hs)
  rw [hk, ← pow_mul] at hs
  have hk2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 17)).mp hs
  rw [hk]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def shifted : ℤ[X] :=
  X^8+C 17*X^7+C 119*X^6+C 442*X^5+C 935*X^4+C 1122*X^3+C 714*X^2+C 204*X+C 17

private theorem shifted_monic : shifted.Monic := by unfold shifted; monicity <;> decide

private theorem shifted_irreducible : Irreducible shifted := by
  have hp : Prime (17 : ℤ) := by norm_num
  have hd : shifted.degree = 8 := by unfold shifted; compute_degree <;> decide
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(17 : ℤ)})
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [shifted_monic, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hd] at hn
    have h8 : n < 8 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow, coeff_X]
  · rw [hd]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [shifted]
  · exact shifted_monic.isPrimitive

private theorem shifted_eq : taylorEquiv (2 : ℤ) (traceRelation (X : ℤ[X])) = shifted := by
  have tx : (taylorEquiv (2 : ℤ)) X = X + C 2 := taylor_X 2
  simp only [traceRelation, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one,
    tx, shifted]
  ring

theorem trace_irreducible : Irreducible (traceRelation (X : ℤ[X])) := by
  apply (MulEquiv.irreducible_iff (taylorEquiv (2 : ℤ))).mp
  rw [shifted_eq]
  exact shifted_irreducible

private theorem trace_monic : (traceRelation (X : ℤ[X])).Monic := by
  unfold traceRelation
  monicity <;> decide

private theorem trace_aeval : aeval integralTrace (traceRelation (X : ℤ[X])) = 0 := by
  simpa [traceRelation, map_ofNat] using trace_is_root

private theorem minpoly_from_root {x : 𝓞 K} {f : ℤ[X]} (irr : Irreducible f) (mon : f.Monic)
    (root : aeval x f = 0) : minpoly ℤ x = f := by
  have hi : IsIntegral ℤ x := ⟨f,mon,root⟩
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd hi root
  have hu : IsUnit q := (irr.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit ℤ x)
  apply eq_of_monic_of_associated (minpoly.monic hi) mon
  rw [hq]
  simpa using ((associated_one_iff_isUnit.mpr hu).mul_left (minpoly ℤ x)).symm

theorem minpoly_trace : minpoly ℤ integralTrace = traceRelation (X : ℤ[X]) :=
  minpoly_from_root trace_irreducible trace_monic trace_aeval

theorem minpoly_shifted : minpoly ℤ (integralTrace-2) = shifted := by
  apply minpoly_from_root shifted_irreducible shifted_monic
  simp only [shifted, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  have h := trace_is_root
  unfold traceRelation at h
  linear_combination h

/-- An explicit generator of norm 17, needed at the ramified prime. -/
theorem norm_shifted_trace : Algebra.norm ℤ (integralTrace-2) = 17 := by
  let δ := integralTrace-2
  have hd : shifted.natDegree = 8 := by unfold shifted; compute_degree <;> decide
  have hi : IsIntegral ℤ δ := ⟨shifted, shifted_monic, minpoly_shifted ▸ minpoly.aeval ℤ δ⟩
  have hc : (Algebra.lmul ℤ (𝓞 K) δ).charpoly = shifted := by
    apply eq_of_monic_of_dvd_of_natDegree_le shifted_monic (LinearMap.charpoly_monic _)
    · rw [← minpoly_shifted]
      exact minpoly.isIntegrallyClosed_dvd hi (Algebra.aeval_self_charpoly_lmul δ)
    · rw [LinearMap.charpoly_natDegree, RingOfIntegers.rank, degree_real, hd]
  change LinearMap.det (Algebra.lmul ℤ (𝓞 K) δ) = 17
  rw [LinearMap.det_eq_sign_charpoly_coeff, hc, RingOfIntegers.rank, degree_real]
  norm_num [shifted]

end Proofs.Beal.SeventeenTraceField
