module

public import Proofs.Beal.SeventeenTraceField
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # The class number of the real cyclotomic field of conductor 17

The residue-field orders in the Minkowski range are 16 and 17.
The two dyadic generators come from the quadratic subfield.
-/

@[expose] public section
namespace Proofs.Beal.SeventeenBaseClassNumber

open NumberField Polynomial SeventeenTraceField SeventeenUnitSieve
open scoped IntermediateField

private theorem reciprocal_orbit {k : Type*} [Field k] [Fintype k] (t : k)
    (ht : traceRelation t = 0) : 17 ∣ Fintype.card k ∨
    17 ∣ Fintype.card k - 1 ∨ 17 ∣ Fintype.card k + 1 := by
  classical
  let E := AlgebraicClosure k
  let f := algebraMap k E
  obtain ⟨p, hchar, n, hp, hpn⟩ := FiniteField.card' k
  let : CharP k p := hchar
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2-C (f t)*X+1 : E[X])
    (by have : (X^2-C (f t)*X+1 : E[X]).degree = 2 := by compute_degree <;> norm_num
        rw [this]; decide)
  have hquad : z^2-f t*z+1 = 0 := by simpa [IsRoot] using hz
  have hn : z ≠ 0 := fun h => by simp [h] at hquad
  have htrace : z+z⁻¹ = f t := by field_simp; linear_combination hquad
  have hrel : traceRelation (f t) = 0 := by
    simpa [traceRelation, map_ofNat] using congrArg f ht
  by_cases h1 : z = 1
  · have ht2 : f t = 2 := by rw [← htrace,h1]; norm_num
    have h17 : (17 : E) = 0 := by rw [ht2] at hrel; norm_num [traceRelation] at hrel; exact hrel
    have hd : p ∣ 17 := (CharP.cast_eq_zero_iff E p 17).mp h17
    have : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd
    exact Or.inl (this ▸ hpn ▸ dvd_pow_self p n.ne_zero)
  have h17 : z^17 = 1 := by
    have id : (z-1)*z^8*traceRelation (z+z⁻¹) = z^17-1 := by
      unfold traceRelation
      field_simp
      ring
    rw [htrace,hrel,mul_zero] at id
    exact sub_eq_zero.mp id.symm
  have hprim : IsPrimitiveRoot z 17 := isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    ((Polynomial.mem_nthRootsFinset (by decide) 1).mpr h17) h1
  let q := Fintype.card k
  have hf : z^q + (z^q)⁻¹ = z+z⁻¹ := by
    calc
      z^q + (z^q)⁻¹ = (z+z⁻¹)^q := by
        dsimp [q]; rw [hpn, add_pow_expChar_pow, inv_pow]
      _ = z+z⁻¹ := by rw [htrace, ← map_pow, FiniteField.pow_card]
  have fac : (z^q-z)*(z^q-z⁻¹) = 0 := by
    field_simp at hf ⊢
    linear_combination hf
  rcases mul_eq_zero.mp fac with h | h
  · right; left
    apply hprim.dvd_of_pow_eq_one
    apply mul_right_cancel₀ hn
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos : 1 ≤ q), sub_eq_zero.mp h]
  · right; right
    apply hprim.dvd_of_pow_eq_one
    rw [pow_succ, sub_eq_zero.mp h, inv_mul_cancel₀ hn]

private theorem small_card_sieve : ∀ n : Fin 49, IsPrimePow n.val →
    (17 ∣ n.val ∨ 17 ∣ n.val-1 ∨ 17 ∣ n.val+1) → n.val = 16 ∨ n.val = 17 := by
  decide +kernel

theorem small_residue_card {k : Type*} [Field k] [Fintype k] (t : k)
    (ht : traceRelation t = 0) (h : Fintype.card k ≤ 48) :
    Fintype.card k = 16 ∨ Fintype.card k = 17 :=
  small_card_sieve ⟨Fintype.card k, by omega⟩ (FiniteField.isPrimePow_card k) (reciprocal_orbit t ht)

def dyadicGenerator {R : Type*} [CommRing R] (t : R) : R :=
  -t^7-t^6+6*t^5+6*t^4-10*t^3-9*t^2+5*t+3

theorem dyadic_equation {R : Type*} [CommRing R] (t : R) (ht : traceRelation t = 0) :
    (dyadicGenerator t)^2 - 3*dyadicGenerator t - 2 = 0 := by
  unfold dyadicGenerator
  unfold traceRelation at ht
  linear_combination (t^6+t^5-5*t^4-6*t^3+6*t^2+7*t-2)*ht

private noncomputable def quadZ : ℤ[X] := X^2-3*X-2

private theorem quad_monic : quadZ.Monic := by unfold quadZ; monicity <;> decide

private theorem quad_irred : Irreducible quadZ := by
  have hd : quadZ.natDegree = 2 := by unfold quadZ; compute_degree <;> decide
  apply (quad_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  rw [roots_eq_zero_iff_not_isRoot quad_monic.ne_zero]
  intro x hx
  have he : x^2-3*x-2=0 := by simpa [IsRoot,quadZ] using hx
  have hh := congrArg (fun n : ℤ => (n : ZMod 3)) he
  have check : ∀ v : ZMod 3, v^2-3*v-2 ≠ 0 := by decide +kernel
  exact check x (by simpa using hh)

theorem norm_dyadic_of_equation (g : 𝓞 K) (hg : g^2-3*g-2=0) : Algebra.norm ℤ g = 16 := by
  let x : K := g
  let Q := quadZ.map (Int.castRingHom ℚ)
  have hQ : Irreducible Q := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast quad_monic.isPrimitive).mp quad_irred
  have hmon : Q.Monic := quad_monic.map _
  have hx : aeval x Q = 0 := by
    have hx' := congrArg (algebraMap (𝓞 K) K) hg
    simpa [Q,quadZ,x,map_ofNat] using hx'
  have hi : IsIntegral ℚ x := ⟨Q,hmon,hx⟩
  have hmin := (minpoly.eq_of_irreducible_of_monic hQ hx hmon).symm
  have hd : (minpoly ℚ x).natDegree = 2 := by rw [hmin]; simp [Q,quadZ]; compute_degree <;> norm_num
  have h2 : Module.finrank ℚ ℚ⟮x⟯ = 2 := by
    rw [(IntermediateField.adjoin.powerBasis hi).finrank, IntermediateField.adjoin.powerBasis_dim, hd]
  have h4 := Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K
  rw [h2,degree_real] at h4
  have h4' : Module.finrank ℚ⟮x⟯ K = 4 := by omega
  have smallNorm : Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ x) = -2 := by
    rw [← IntermediateField.adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      IntermediateField.adjoin.powerBasis_dim, hd, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, hmin]
    norm_num [Q,quadZ]
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_norm_adjoin ℚ x, smallNorm, h4']
  norm_num

open scoped NumberField nonZeroDivisors
open NumberField.InfinitePlace

private theorem principal_of_norm {I : Ideal (𝓞 K)} {w : 𝓞 K} (hm : w ∈ I)
    (hn : (Algebra.norm ℤ w).natAbs = I.absNorm) (hpos : I.absNorm ≠ 0) : I.IsPrincipal := by
  have hi : I.toAddSubgroup.FiniteIndex := ⟨by rwa [← Ideal.absNorm_eq_index]⟩
  have heq : Ideal.span {w} = I := by
    apply Submodule.toAddSubgroup_injective
    apply AddSubgroup.eq_of_index_dvd_index (show Ideal.span {w} ≤ I from
      (Ideal.span_singleton_le_iff_mem I).mpr hm)
    rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, Ideal.absNorm_span_singleton, hn]
  exact ⟨w, heq.symm⟩

/-- Every ideal class in the real octic field of conductor 17 is principal. -/
theorem base_class_number : NumberField.classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hM
  let J : Ideal (𝓞 K) := I
  have hJ : J.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let k := (𝓞 K) ⧸ J
  let _ : Field k := Ideal.Quotient.field J
  have hn : J.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have hf : Nat.card k ≠ 0 := by simpa [Ideal.absNorm_eq_natCard] using hn
  let _ : Finite k := Nat.finite_of_card_ne_zero hf
  let _ : Fintype k := Fintype.ofFinite k
  let red := Ideal.Quotient.mk J
  have ht : traceRelation (red integralTrace) = 0 := by
    simpa [traceRelation, map_ofNat] using congrArg red trace_is_root
  have bound : J.absNorm ≤ 48 := by
    rw [nrComplexPlaces_eq_zero_iff.mpr inferInstance, degree_real] at hM
    have hd : |(discr K : ℝ)| ≤ (20300 : ℝ)^2 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (show (discr K).natAbs ≤ 20300^2 from discr_le.trans (by decide))
    have hs := Real.sqrt_le_sqrt hd
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20300)] at hs
    by_contra! h
    have hl : (49 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := by exact_mod_cast h
    norm_num at hM
    linarith
  have card : Fintype.card k = J.absNorm := by
    rw [Ideal.absNorm_eq_natCard, ← Nat.card_eq_fintype_card]
  have hc := FiniteField.cast_card_eq_zero k
  rcases small_residue_card _ ht (card ▸ bound) with h16 | h17
  · have htwo : (2 : k) = 0 := by
      by_contra h
      apply pow_ne_zero 4 h
      rw [h16] at hc
      norm_num at hc ⊢
      exact hc
    let g := dyadicGenerator integralTrace
    have he : g^2-3*g-2=0 := dyadic_equation _ trace_is_root
    have he' : (3-g)^2-3*(3-g)-2=0 := by linear_combination he
    have prod : g*(3-g) = -2 := by linear_combination -he
    have redprod := congrArg red prod
    simp only [map_mul, map_sub, map_ofNat, map_neg, htwo, neg_zero, mul_eq_zero] at redprod
    rcases redprod with h | h
    · exact principal_of_norm (Ideal.Quotient.eq_zero_iff_mem.mp h)
        (by rw [norm_dyadic_of_equation g he, ← card,h16]; decide) hn
    · have hh : red (3-g) = 0 := by simpa only [map_sub,map_ofNat] using h
      exact principal_of_norm (Ideal.Quotient.eq_zero_iff_mem.mp hh)
        (by rw [norm_dyadic_of_equation (3-g) he', ← card,h16]; decide) hn
  · rw [h17] at hc
    have hzero : red integralTrace - 2 = 0 := by
      by_contra h
      apply pow_ne_zero 8 h
      unfold traceRelation at ht
      linear_combination ht - ((red integralTrace)^7-7*(red integralTrace)^6+
        26*(red integralTrace)^5-65*(red integralTrace)^4+106*(red integralTrace)^3-
        106*(red integralTrace)^2+60*(red integralTrace)-15)*hc
    have hm : red (integralTrace-2) = 0 := by simpa only [map_sub,map_ofNat] using hzero
    exact principal_of_norm (Ideal.Quotient.eq_zero_iff_mem.mp hm)
      (by rw [norm_shifted_trace, ← card,h17]; decide) hn

end Proofs.Beal.SeventeenBaseClassNumber
