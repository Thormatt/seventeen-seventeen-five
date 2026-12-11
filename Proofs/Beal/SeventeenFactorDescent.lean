module

public import Proofs.Beal.SeventeenBaseClassNumber
public import Proofs.Beal.ElevenCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # A fifth-power factor in the real conductor-17 field

Differentiating the homogeneous trace factorization modulo one selected factor
separates that factor from its complement. Only the prime 17 can divide the
trace derivative in common with the selected factor.
-/

@[expose] public section
namespace Proofs.Beal.SeventeenFactorDescent

open NumberField SeventeenTraceField SeventeenUnitSieve

section
variable {R : Type*} [CommRing R]

def cofactor (A B : R) : R :=
  A^8 - A^7*B - 7*A^6*B^2 + 6*A^5*B^3 + 15*A^4*B^4 -
  10*A^3*B^5 - 10*A^2*B^6 + 4*A*B^7 + B^8

theorem factor_sum (a b : R) :
    (a+b)*cofactor (a^2+b^2) (a*b) = a^17+b^17 := by unfold cofactor; ring

def traceDerivative (t : R) : R := 8*t^7+7*t^6-42*t^5-30*t^4+60*t^3+30*t^2-20*t-4

theorem derivative_dvd {t : R} (ht : traceRelation t = 0) :
    traceDerivative t ∣ 17 := by
  refine ⟨2*t^7+t^6-13*t^5-5*t^4+24*t^3+6*t^2-11*t-1, ?_⟩
  unfold traceDerivative
  unfold traceRelation at ht
  linear_combination (-16*t^6-6*t^5+75*t^4+20*t^3-84*t^2-12*t+13)*ht

private theorem difference_dvd {t : R} (ht : traceRelation t = 0) : t-2 ∣ 17 := by
  refine ⟨-(t^7+3*t^6-t^5-8*t^4-t^3+8*t^2+6*t+8), ?_⟩
  unfold traceRelation at ht
  linear_combination ht

/-- First two terms of the homogeneous trace polynomial in powers of L=A+tB. -/
theorem separate {t : R} (ht : traceRelation t = 0) (A B : R) :
    ∃ H : R, cofactor A B = (A+t*B) * (-traceDerivative t*B^7+(A+t*B)*H) := by
  let L := A+t*B
  refine ⟨(28*t^6+21*t^5-105*t^4-60*t^3+90*t^2+30*t-10)*B^6
    -(56*t^5+35*t^4-140*t^3-60*t^2+60*t+10)*L*B^5
    +5*(14*t^4+7*t^3-21*t^2-6*t+3)*L^2*B^4
    -(56*t^3+21*t^2-42*t-6)*L^3*B^3+7*(4*t^2+t-1)*L^4*B^2
    -(8*t+1)*L^5*B+L^6, ?_⟩
  unfold cofactor traceDerivative L
  unfold traceRelation at ht
  linear_combination B^8*ht

/-- The chosen quadratic factor is coprime to the full complementary factor. -/
theorem separated_factor {t a b c : R} (ht : traceRelation t = 0)
    (hab : IsCoprime a b) (hs : IsCoprime (a+b) 17) (hc : IsCoprime c 17)
    (he : a^17+b^17 = c^5) :
    ∃ D : R, (a^2+b^2+t*(a*b))*D = c^5 ∧ IsCoprime (a^2+b^2+t*(a*b)) D := by
  let L := a^2+b^2+t*(a*b)
  obtain ⟨H,hH⟩ := separate ht (a^2+b^2) (a*b)
  let D := -traceDerivative t*(a*b)^7 + L*H
  have prod : L*((a+b)*D) = c^5 := by
    rw [← he, ← factor_sum, hH]
    change L*((a+b)*D) = (a+b)*(L*D)
    ring
  have la : IsCoprime L (a*b) := by
    apply IsCoprime.mul_right
    · convert hab.symm.pow_left (m := 2) |>.add_mul_left_left (a+t*b) using 1
      unfold L
      ring
    · convert hab.pow_left (m := 2) |>.add_mul_left_left (b+t*a) using 1
      unfold L
      ring
  have sprod : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa [add_comm] using hab.mul_add_left_left 1)
  have ls : IsCoprime L (a+b) := by
    have h := ((hs.of_isCoprime_of_dvd_right (difference_dvd ht)).mul_right sprod).add_mul_left_right (a+b)
    convert h.symm using 1
    unfold L
    ring
  have h17 := hc.pow_left (m := 5) |>.of_isCoprime_of_dvd_left (show L ∣ c^5 from ⟨_,prod.symm⟩)
  have ld := (h17.of_isCoprime_of_dvd_right (derivative_dvd ht)).neg_right
  exact ⟨_, prod, ls.mul_right ((ld.mul_right (la.pow_right (n := 7))).add_mul_left_right H)⟩

end

theorem coprime_inputs {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) : IsCoprime a b := by
  have hd : (Int.gcd a b : ℤ) ∣ c^5 := by
    rw [← he]
    exact dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_right.isUnit_of_dvd hd
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu)))

/-- A primitive integer solution away from 17 yields a fifth power up to
an integral unit in the actual maximal real cyclotomic subfield. -/
theorem integer_factor {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) :
    ∃ (ε : (𝓞 K)ˣ) (w : 𝓞 K),
      (a : 𝓞 K)^2 + (b : 𝓞 K)^2 + integralTrace*(a*b) = (ε : 𝓞 K)*w^5 := by
  let : IsPrincipalIdealRing (𝓞 K) := classNumber_eq_one_iff.mp SeventeenBaseClassNumber.base_class_number
  have hab := coprime_inputs hg he
  have hp : Prime (17 : ℤ) := by norm_num
  have hs := (hp.coprime_iff_not_dvd.mpr h17).symm
  have hc : IsCoprime c (17 : ℤ) := by
    apply IsCoprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hc
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    have h := congrArg (fun n : ℤ => (n : ZMod 17)) he
    push_cast at h
    rw [ZMod.pow_card, ZMod.pow_card, (ZMod.intCast_zmod_eq_zero_iff_dvd c 17).mpr hc] at h
    apply h17
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 17).mp
    simpa using h
  let f := Int.castRingHom (𝓞 K)
  obtain ⟨D,hD,hcop⟩ := separated_factor trace_is_root (a := f a) (b := f b) (c := f c)
    (hab.map f) (by simpa [map_ofNat] using hs.map f) (by simpa [map_ofNat] using hc.map f)
    (by simpa using congrArg f he)
  obtain ⟨w,ε,hε⟩ := exists_associated_pow_of_mul_eq_pow' hcop hD
  exact ⟨ε,w, by simpa [mul_comm, f] using hε.symm⟩

/-- Every primitive nonzero solution with 17 not dividing a+b produces a point
on a fifth-power twist. Its rational ordinate differs from both trivial ordinates. -/
theorem primitive_curve_point {a b c : ℤ} (hne : a*b*c ≠ 0) (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) :
    ∃ (ε : (𝓞 K)ˣ) (x : K), elevenOrdinate a b ≠ 1 ∧ elevenOrdinate a b ≠ -1 ∧
      (2-realTrace)*(elevenOrdinate a b : K)^2 =
        4*((ε : 𝓞 K) : K)*x^5-(2+realTrace) := by
  have hp : Prime (17 : ℤ) := by norm_num
  obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17) (coprime_inputs hg he)
    (hp.coprime_iff_not_dvd.mpr h17).symm he
  obtain ⟨ε,w,hw⟩ := integer_factor hg he h17
  have hs : a+b ≠ 0 := fun h => h17 (h ▸ dvd_zero _)
  have hab : a*b ≠ 0 := fun h => hne (by rw [h,zero_mul])
  have endpts := mt (elevenOrdinate_endpoints hs) hab
  refine ⟨ε,(w : K)/(u : K)^2,fun h => endpts (.inl h),fun h => endpts (.inr h),?_⟩
  have hsK : (a : K)+b ≠ 0 := by exact_mod_cast hs
  have huK : (a : K)+b=(u : K)^5 := by exact_mod_cast hu
  have hden : ((u : K)^2)^5=((a : K)+b)^2 := by rw [huK]; ring
  have hwK : (a : K)^2+(b : K)^2+realTrace*(a*b) = ((ε : 𝓞 K) : K)*(w : K)^5 := by
    have h := congrArg (algebraMap (𝓞 K) K) hw
    simp only [map_add, map_mul, map_pow, map_intCast] at h
    exact h
  simp only [elevenOrdinate, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_intCast, div_pow, hden]
  field_simp [hsK]
  linear_combination 4*hwK

end Proofs.Beal.SeventeenFactorDescent
