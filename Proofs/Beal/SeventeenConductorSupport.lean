module

public import Proofs.Beal.SeventeenKummerEvaluation
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic.NormNum.Prime

/-! # The exceptional primes of the conductor-85 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenConductorSupport

open NumberField IsDedekindDomain Polynomial

abbrev E := CyclotomicField 85 ℚ
abbrev O := 𝓞 E
private instance : NeZero ((85 : ℕ) : ℚ) := ⟨by norm_num⟩
instance : IsCyclotomicExtension {85} ℚ E := CyclotomicField.isCyclotomicExtension 85 ℚ

noncomputable abbrev ζ := IsCyclotomicExtension.zeta 85 ℚ E
private theorem primitive : IsPrimitiveRoot ζ 85 := IsCyclotomicExtension.zeta_spec 85 ℚ E

def exponent : (ZMod 85)ˣ := ⟨16,16,by decide,by decide⟩

/-- The automorphism with exponent −1 modulo 17 and 1 modulo 5. -/
noncomputable def j : E ≃ₐ[ℚ] E :=
  (IsCyclotomicExtension.Rat.galEquivZMod 85 E).symm exponent

theorem j_zeta : j ζ = ζ^16 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 85 E j primitive.pow_eq_one]
  simp [j,exponent,ZMod.val_ofNat]

noncomputable def z : E := ζ^5
noncomputable abbrev ξ := ζ^17

theorem primitive_z : IsPrimitiveRoot z 17 := by
  exact primitive.pow_div_gcd 5 (by decide)

theorem j_z : j z = z⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ (primitive_z.ne_zero (by decide))).mp
  change j (ζ^5) * ζ^5 = 1
  rw [map_pow,j_zeta,←pow_mul,←pow_add]
  exact primitive.pow_eq_one

theorem j_xi : j ξ = ξ := by
  change j (ζ^17) = ζ^17
  rw [map_pow,j_zeta,←pow_mul,show 16*17=85*3+17 by decide,pow_add,pow_mul,
    primitive.pow_eq_one,one_pow,one_mul]

noncomputable abbrev jO := RingOfIntegers.mapRingEquiv j.toRingEquiv
private noncomputable abbrev gen : O := primitive.toInteger

private theorem j_gen : jO gen = gen^16 := Subtype.ext j_zeta
private theorem gen_order : gen^85=1 := Subtype.ext primitive.pow_eq_one

private theorem ringHom_ext {S : Type*} [CommRing S] {f g : O →+* S}
    (hg : f gen = g gen) : f=g := by
  have h := primitive.integralPowerBasis.algHom_ext (f:=f.toIntAlgHom) (g:=g.toIntAlgHom)
    (by simpa using hg)
  exact congrArg AlgHom.toRingHom h

/-- At 2 the induced residue map is fourth Frobenius. -/
theorem reduction_two (p : HeightOneSpectrum O) (h2 : (2:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = (Ideal.Quotient.mk p.asIdeal x)^16 := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : CharP R 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    (by change (2:R) = 0; rw [← map_ofNat red 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  have hh : red.comp jO.toRingHom = (iterateFrobenius R 2 4).comp red := by
    apply ringHom_ext
    change red (jO gen) = (red gen)^16
    rw [j_gen,map_pow]
  exact DFunLike.congr_fun hh x

/-- At 17 the induced residue map is the identity. -/
theorem reduction_seventeen (p : HeightOneSpectrum O) (h17 : (17:O) ∈ p.asIdeal) (x : O) :
    Ideal.Quotient.mk p.asIdeal (jO x) = Ideal.Quotient.mk p.asIdeal x := by
  let R := O ⧸ p.asIdeal
  let red : O →+* R := Ideal.Quotient.mk p.asIdeal
  let : p.asIdeal.IsPrime := p.isPrime
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : CharP R 17 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 17)).mpr
    (by change (17:R) = 0; rw [← map_ofNat red 17]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h17)
  have hz : (red gen)^5=1 := by
    apply frobenius_inj R 17
    change ((red gen)^5)^17 = (1:R)^17
    rw [←pow_mul,show 5*17=85 by decide,←map_pow,gen_order,map_one,one_pow]
  have hh : red.comp jO.toRingHom = red := by
    apply ringHom_ext
    change red (jO gen)=red gen
    rw [j_gen,map_pow,show 16=5*3+1 by decide,pow_add,pow_mul,hz,one_pow,one_mul,pow_one]
  exact DFunLike.congr_fun hh x

/-- Each prime over 2 or 17 is preserved individually. -/
theorem exceptional_ideal (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (17:O) ∈ p.asIdeal) : p.asIdeal.map jO = p.asIdeal := by
  let : p.asIdeal.IsPrime := p.isPrime
  have stays (x : O) : jO x ∈ p.asIdeal ↔ x ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
    rcases hp with h | h
    · rw [reduction_two p h,pow_eq_zero_iff (by decide : 16 ≠ 0)]
    · rw [reduction_seventeen p h]
  ext y
  obtain ⟨x,rfl⟩ := jO.surjective y
  exact Ideal.apply_mem_of_equiv_iff.trans (stays x).symm

/-- The normalized valuation in the fraction field is preserved at each
exceptional prime, including on fractions with poles. -/
theorem exceptional_valuation (p : HeightOneSpectrum O)
    (hp : (2:O) ∈ p.asIdeal ∨ (17:O) ∈ p.asIdeal) (x : E) :
    p.valuation E (j x) = p.valuation E x := by
  have stable := exceptional_ideal p hp
  have layers (a : O) (m : ℕ) : jO a ∈ p.asIdeal^m ↔ a ∈ p.asIdeal^m := by
    have hm : (p.asIdeal^m).map jO = p.asIdeal^m := by rw [Ideal.map_pow,stable]
    simpa only [hm] using Ideal.apply_mem_of_equiv_iff (I:=p.asIdeal^m) (f:=jO) (x:=a)
  have integral (a : O) : p.intValuation (jO a) = p.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have hja : jO a ≠ 0 := fun h => ha (jO.injective (h.trans (map_zero jO).symm))
    have le (m : ℕ) := (p.intValuation_le_pow_iff_mem (jO a) m).trans
      ((layers a m).trans (p.intValuation_le_pow_iff_mem a m).symm)
    apply le_antisymm
    · rw [p.intValuation_eq_exp_neg_multiplicity ha]
      apply (le _).mpr
      rw [p.intValuation_eq_exp_neg_multiplicity ha]
    · rw [p.intValuation_eq_exp_neg_multiplicity hja]
      apply (le _).mp
      rw [p.intValuation_eq_exp_neg_multiplicity hja]
  have val (a : O) : p.valuation E (j (algebraMap O E a)) = p.valuation E (algebraMap O E a) := by
    change p.valuation E (algebraMap O E (jO a)) = _
    simpa only [p.valuation_of_algebraMap] using integral a
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,map_div₀,val,val]

inductive Twist
  | oddRamified
  | evenUnramified
  | oddUnramified

noncomputable def ratio : E := (1+z)/(1-z)

/-- The three anti-invariant square roots of the constant terms of the curves. -/
noncomputable def branch : Twist → E
  | .oddRamified => 16*17^4*ratio
  | .evenUnramified => (2-(z+z⁻¹))^3*ratio/2
  | .oddUnramified => 17*ratio/2

private theorem j_ratio : j ratio = -ratio := by
  have hz := primitive_z.ne_zero (by decide)
  have h1 : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (primitive_z.ne_one (by decide)))
  have hi : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (primitive_z.inv.ne_one (by decide)))
  simp only [ratio,map_div₀,map_add,map_sub,map_one,j_z]
  rw [← neg_div, div_eq_div_iff hi h1]
  field_simp [hz]
  ring

theorem j_branch (t : Twist) : j (branch t) = -branch t := by
  cases t <;> simp only [branch,map_mul,map_pow,map_ofNat,map_div₀,map_sub,map_add,map_inv₀,
    j_z,inv_inv,j_ratio] <;> ring

private theorem branch_ne_zero (t : Twist) : branch t ≠ 0 := by
  have hz := primitive_z.ne_zero (by decide)
  have h1 : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (primitive_z.ne_one (by decide)))
  have hplus : 1+z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    have hp := primitive_z.pow_eq_one
    rw [he] at hp
    norm_num at hp
  have hδ : 2-(z+z⁻¹) ≠ 0 := by
    rw [show 2-(z+z⁻¹) = -(1-z)^2/z by field_simp [hz]; ring]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h1)) hz
  have hr : ratio ≠ 0 := div_ne_zero hplus h1
  cases t <;> simp [branch,hr,hδ]

open SeventeenKummerEvaluation

/-- An invariant Mumford pair on any of the three curves avoids the branch locus. -/
theorem avoids_branch (t : Twist) {u v : E[X]} (jv : v.map j.toRingHom = v)
    (h : u ∣ X^5+C ((branch t)^2)-v^2) : u.coeff 0 ≠ 0 := by
  intro hz
  have hc := eval_eq_zero_of_dvd_of_eval_eq_zero h
    (by simpa only [←coeff_zero_eq_eval_zero] using hz : u.eval 0=0)
  simp only [eval_sub,eval_add,eval_pow,eval_X,eval_C,zero_pow (by decide : 5 ≠ 0),zero_add,
    ← coeff_zero_eq_eval_zero] at hc
  have hfix : j (v.coeff 0) = v.coeff 0 := by
    change j.toRingHom (v.coeff 0) = v.coeff 0
    simpa only [coeff_map] using congrArg (fun f : E[X] => f.coeff 0) jv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hc).symm with H | H
  · rw [H,j_branch] at hfix
    exact branch_ne_zero t (by linear_combination -(1/2:E)*hfix)
  · rw [H,map_neg,j_branch,neg_neg] at hfix
    exact branch_ne_zero t (by linear_combination (1/2:E)*hfix)

/-- For every reduced divisor over the fixed field, represented by its invariant
Mumford coefficients in E, the normalized order of its descent ratio is a
multiple of five at every finite prime of the conductor-85 field. -/
theorem all_prime_orders (t : Twist) {u v : E[X]} (hu : u.Monic) (hd : u.natDegree ≤ 2)
    (ju : u.map j.toRingHom = u) (jv : v.map j.toRingHom = v)
    (h : u ∣ X^5+C ((branch t)^2)-v^2) (p : HeightOneSpectrum O) :
    (5:ℤ) ∣ WithZero.log (p.valuation E (value u v (branch t)/value u v (-branch t))) := by
  have h0 := avoids_branch t jv h
  by_cases hp : (2:O) ∈ p.asIdeal ∨ (17:O) ∈ p.asIdeal
  · have prod := product_eq_fifth hu (branch t) h
    have nonzero : value u v (branch t) ≠ 0 := left_ne_zero_of_mul
      (prod ▸ pow_ne_zero 5 (mul_ne_zero (pow_ne_zero _ (by norm_num)) h0))
    rw [fixed_prime (p.valuation E) j.toRingEquiv (exceptional_valuation p hp) ju jv (j_branch t) nonzero]
    simp
  · push Not at hp
    have h2 : p.valuation E 2 = 1 := by
      simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K:=E)).mpr hp.1
    have h17 : p.valuation E 17 = 1 := by
      simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K:=E)).mpr hp.2
    have good := three_good_constants (p.valuation E) primitive_z h2 h17
    apply divisor_order hu hd h h0 p
    cases t with
    | oddRamified => exact good.1
    | evenUnramified => exact good.2.1
    | oddUnramified => exact good.2.2

end Proofs.Beal.SeventeenConductorSupport
