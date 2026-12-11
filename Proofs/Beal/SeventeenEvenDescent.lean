module

public import Proofs.Beal.SeventeenGlobalUnits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

/-! # The dyadic condition for the exponent-17 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenDescent

open Polynomial NumberField SeventeenTraceField SeventeenUnitSieve SeventeenReduction
open SeventeenSplitClasses SeventeenGlobalUnits

private abbrev D := AlgebraicClosure (ZMod 2)

private theorem exists_trace : ∃ t : D, t^4 = t+1 := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root (k := D) (X^4-X-1 : D[X])
    (by have hd : (X^4-X-1 : D[X]).degree = 4 := by compute_degree <;> first | exact one_ne_zero | decide
        rw [hd]; decide)
  refine ⟨t,?_⟩
  change eval t _ = 0 at h
  simp only [eval_sub, eval_pow, eval_X, eval_one] at h
  linear_combination h

section
variable {R : Type*} [Field R] [CharP R 2] (t : R) (ht : t^4=t+1)
include ht

private theorem dyadic_root : traceRelation t = 0 := by
  unfold traceRelation
  linear_combination (t^4+t^3-7*t^2-5*t+17)*ht + (2*t^3-11*t^2+4*t+9)*(CharP.cast_eq_zero R 2)

private theorem frobenius_trace : t^16=t := by
  linear_combination (t^12+t^9+t^8+t^6+2*t^5+t^4+t^3+3*t^2+3*t+2)*ht + (2*t^3+3*t^2+2*t+1)*(CharP.cast_eq_zero R 2)

private theorem double_cube : (circular t 0 ^ 2)^3 = t^3 := by
  have h : circular t 0 = t^2+1 := by
    change -t^7-t^6+6*t^5+5*t^4-10*t^3-6*t^2+4*t+1 = _
    linear_combination (-t^3-t^2+6*t+4)*ht + (-6*t^3-t^2+7*t+2)*(CharP.cast_eq_zero R 2)
  rw [h]
  linear_combination (t^8+6*t^6+t^5+16*t^4+6*t^3+27*t^2+17*t+37)*ht + (16*t^3+25*t^2+27*t+19)*(CharP.cast_eq_zero R 2)

private theorem all_cube : (∏ i : Fin 7, circular t i)^3 = t^3 := by
  have h6 : circular t 6 * (1) = t^3+t^2+t := by
    change (-t^4-t^3+3*t^2+2*t-1) * _ = _
    linear_combination (-1)*ht + (-t^3+t^2-1)*(CharP.cast_eq_zero R 2)
  have h5 : circular t 5 * (t^3+t^2+t) = t^3+t := by
    change (t^3+t^2-2*t-1) * _ = _
    linear_combination (t^2+2*t)*ht + (-t^3)*(CharP.cast_eq_zero R 2)
  have h4 : circular t 4 * (t^3+t) = t^2+t+1 := by
    change (-t^5-t^4+4*t^3+3*t^2-3*t-1) * _ = _
    linear_combination (-t^4-t^3+3*t^2+t-1)*ht + (2*t^3-t-1)*(CharP.cast_eq_zero R 2)
  have h3 : circular t 3 * (t^2+t+1) = t^2+t := by
    change (t^2+t-1) * _ = _
    linear_combination (1)*ht + (t^3)*(CharP.cast_eq_zero R 2)
  have h2 : circular t 2 * (t^2+t) = t^3+1 := by
    change (-t^6-t^5+5*t^4+4*t^3-6*t^2-3*t+1) * _ = _
    linear_combination (-t^4-2*t^3+4*t^2+8*t-5)*ht + (-4*t^3+5*t^2+2*t-3)*(CharP.cast_eq_zero R 2)
  have h1 : circular t 1 * (t^3+1) = t^3 := by
    change (t+1) * _ = _
    linear_combination (1)*ht + (t+1)*(CharP.cast_eq_zero R 2)
  have h0 : circular t 0 * (t^3) = t^3+t^2+t := by
    change (-t^7-t^6+6*t^5+5*t^4-10*t^3-6*t^2+4*t+1) * _ = _
    linear_combination (-t^6-t^5+6*t^4+4*t^3-12*t^2-t+14)*ht + (-4*t^3-7*t^2+6*t+7)*(CharP.cast_eq_zero R 2)
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  change (circular t 0 * (circular t 1 * (circular t 2 * (circular t 3 * (circular t 4 *
    (circular t 5 * (circular t 6 * 1)))))))^3 = _
  rw [h6, h5, h4, h3, h2, h1, h0]
  linear_combination (t^5+3*t^4+6*t^3+8*t^2+10*t+12)*ht + (7*t^3+9*t^2+11*t+6)*(CharP.cast_eq_zero R 2)

end

private theorem fixed_integral (t : D) (ht : t^4=t+1) (x : 𝓞 K) :
    (specialize t (dyadic_root t ht) x)^16 = specialize t (dyadic_root t ht) x := by
  let f := specialize t (dyadic_root t ht)
  let φ := (iterateFrobenius D 2 4).toIntAlgHom
  have eq : φ.comp f = f := by
    apply traceBasis.algHom_ext
    rw [traceBasis_gen, AlgHom.comp_apply]
    change φ (specialize t _ integralTrace) = specialize t _ integralTrace
    rw [specialize_trace]
    exact frobenius_trace t ht
  exact DFunLike.congr_fun eq x

/-- With both bases odd the specialization is the trace itself, which cannot
be a fifth power in the field of sixteen elements. -/
theorem odd_not_fifth {a b : ℤ} (hodd : ¬ (2:ℤ) ∣ a*b) (w : 𝓞 K) :
    (a : 𝓞 K)^2+(b : 𝓞 K)^2+integralTrace*(a*b) ≠ w^5 := by
  obtain ⟨t, ht⟩ := exists_trace
  let f := specialize t (dyadic_root t ht)
  have hn : (a : ZMod 2)*(b : ZMod 2) ≠ 0 := by
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 2).mp hodd
  have h := (show ∀ x y : ZMod 2, x*y ≠ 0 → x=1 ∧ y=1 by decide) a b hn
  have ha : (a : D) = 1 := by simpa using congrArg (algebraMap (ZMod 2) D) h.1
  have hb : (b : D) = 1 := by simpa using congrArg (algebraMap (ZMod 2) D) h.2
  intro hw
  have eqn := congrArg f hw
  have htr : f integralTrace = t := specialize_trace _ _
  have htwo : (1 : D)+1=0 := by linear_combination CharP.cast_eq_zero D 2
  simp only [map_add,map_pow,map_intCast,map_mul,ha,hb,one_pow,mul_one,
    htr,htwo,zero_add] at eqn
  have hfw : f w ≠ 0 := by
    intro hz
    simp [hz] at eqn
    simp [eqn] at ht
  have h15 : (f w)^15=1 := by
    apply mul_right_cancel₀ hfw
    rw [one_mul, ← pow_succ]
    exact fixed_integral t ht w
  have ht3 : t^3=1 := by rw [eqn, ← pow_mul]; exact h15
  exact one_ne_zero (show (1 : D) = 0 by linear_combination -ht + t*ht3)

set_option maxHeartbeats 1200000 in
/-- In the even-base branch the integral word is a fifth power in the dyadic
residue field, excluding both exceptional words from the split-prime test. -/
theorem even_word_at_two {a b : ℤ} (nz : (a : ZMod 2) ≠ 0 ∨ (b : ZMod 2) ≠ 0)
    (heven : (2:ℤ) ∣ a*b)
    (e : Word) (w : 𝓞 K) (hw : (a : 𝓞 K)^2+(b : 𝓞 K)^2+integralTrace*(a*b) =
      (∏ i, circular integralTrace i ^ (e i).val)*w^5) :
    e ≠ doubleFirst ∧ e ≠ fun _ => 1 := by
  obtain ⟨t,ht⟩ := exists_trace
  let f := specialize t (dyadic_root t ht)
  have mul0 : (a : ZMod 2)*(b : ZMod 2) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr heven
  have sq := (show ∀ x y : ZMod 2, x*y=0 → (x≠0 ∨ y≠0) → x^2+y^2=1 by decide) a b mul0 nz
  have hm : (a : D)*(b : D)=0 := by simpa using congrArg (algebraMap (ZMod 2) D) mul0
  have hs : (a : D)^2+(b : D)^2=1 := by
    simpa only [map_add, map_pow, map_intCast, map_one] using congrArg (algebraMap (ZMod 2) D) sq
  have hc (i : Fin 7) : f (circular integralTrace i) = circular t i :=
    (map_circular f.toRingHom integralTrace i).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact congrArg (fun v : D => circular v i) (specialize_trace t _))
  have h := congrArg f hw
  simp only [map_add, map_pow, map_mul, map_intCast, map_prod, hc, hm, mul_zero, add_zero, hs] at h
  have hn : f w ≠ 0 := by intro hz; simp [hz] at h
  have h15 : (f w)^15=1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul, ← pow_succ]
    exact fixed_integral t ht w
  have hcube := congrArg (fun v : D => v^3) h
  simp only [one_pow, mul_pow, ← pow_mul, show 5*3=15 by decide, h15, mul_one] at hcube
  have ht3 : t^3 ≠ 1 := by
    intro hh
    have : (1 : D) = 0 := by linear_combination -ht + t*hh
    exact one_ne_zero this
  constructor
  · rintro rfl
    have he : (∏ i : Fin 7, circular t i ^ (doubleFirst i).val) = circular t 0 ^ 2 := by
      rw [Finset.prod_eq_single (0 : Fin 7)]
      · rfl
      · intro i _ hi
        simp [doubleFirst, hi]
      · simp
    rw [he, double_cube t ht] at hcube
    exact ht3 hcube.symm
  · rintro rfl
    simp only [show (1 : ZMod 5).val = 1 by decide, pow_one] at hcube
    rw [all_cube t ht] at hcube
    exact ht3 hcube.symm

/-- Away from 17 an even-base primitive solution has an untwisted fifth-power
factor and its base product is divisible by both 101 and 271. -/
theorem even_descent {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) (heven : (2:ℤ) ∣ a*b) :
    (27371 : ℤ) ∣ a*b ∧ ∃ w : 𝓞 K, (a : 𝓞 K)^2+(b : 𝓞 K)^2+integralTrace*(a*b) = w^5 := by
  obtain ⟨hab,e,w,hw⟩ := represented_factor hg he h17
  have nz : (a : ZMod 2) ≠ 0 ∨ (b : ZMod 2) ≠ 0 := by
    by_contra! h
    obtain ⟨u,v,hv⟩ := hab.map (Int.castRingHom (ZMod 2))
    change u*(a : ZMod 2)+v*(b : ZMod 2)=1 at hv
    simp only [h.1,h.2,mul_zero,add_zero] at hv
    exact (by decide : (0 : ZMod 2) ≠ 1) hv
  obtain ⟨hd,ha⟩ := even_word_at_two nz heven e w hw
  rcases integer_word_classes hab e w hw with ⟨rfl,hm⟩ | h | h
  · exact ⟨hm,w,by simpa using hw⟩
  · exact (hd h.1).elim
  · exact (ha h.1).elim

/-- The even-base branch reduces to a single curve with rational ordinate
different from its two trivial values. -/
theorem untwisted_curve {a b c : ℤ} (hne : a*b*c ≠ 0) (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) (heven : (2:ℤ) ∣ a*b) :
    ∃ x : K, elevenOrdinate a b ≠ 1 ∧ elevenOrdinate a b ≠ -1 ∧
      (2-realTrace)*(elevenOrdinate a b : K)^2 = 4*x^5-(2+realTrace) := by
  obtain ⟨_,w,hw⟩ := even_descent hg he h17 heven
  have hp : Prime (17 : ℤ) := by norm_num
  obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17) (represented_factor hg he h17).1
    (hp.coprime_iff_not_dvd.mpr h17).symm he
  have hs : a+b ≠ 0 := fun h => h17 (h ▸ dvd_zero _)
  have hab : a*b ≠ 0 := fun h => hne (by rw [h,zero_mul])
  have endpts := mt (elevenOrdinate_endpoints hs) hab
  refine ⟨(w:K)/(u:K)^2, fun h => endpts (.inl h), fun h => endpts (.inr h),?_⟩
  apply elevenCurve_of_fifth_powers hs hu
  have hh := congrArg (algebraMap (𝓞 K) K) hw
  simp only [map_add, map_mul, map_pow, map_intCast] at hh
  have hk : (a:K)^2+(b:K)^2+realTrace*(a*b)=(w:K)^5 := hh
  linear_combination hk

/-- The previous 850 bound strengthens to 23,265,350 without any extra
number-field assumption. -/
theorem branch_170 {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h170 : (170:ℤ) ∣ a*b) : (23265350 : ℤ) ∣ a*b := by
  have hp : Prime (17:ℤ) := by norm_num
  have h17 : ¬ (17:ℤ) ∣ a+b := by
    intro hs
    have both : (17:ℤ) ∣ a ∧ (17:ℤ) ∣ b := by
      rcases hp.dvd_mul.mp ((by decide : (17:ℤ) ∣ 170).trans h170) with h | h
      · exact ⟨h,by simpa using dvd_sub hs h⟩
      · exact ⟨by simpa using dvd_sub hs h,h⟩
    have hc : (17:ℤ) ∣ c^5 := he ▸ dvd_add
      (both.1.trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
      (both.2.trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
    exact hp.not_isUnit ((Int.isCoprime_iff_gcd_eq_one.mpr hg).isUnit_of_dvd'
      (Int.dvd_coe_gcd both.1 both.2) (hp.dvd_of_dvd_pow hc))
  have h1 := seventeen_branch hg he h170
  have h2 := (even_descent hg he h17 ((by decide : (2:ℤ) ∣ 170).trans h170)).1
  exact (show IsCoprime (850:ℤ) 27371 by decide).mul_dvd h1 h2

end Proofs.Beal.SeventeenEvenDescent
