module

public import Proofs.Beal.SeventeenEvenDescent
import Mathlib.Tactic.NormNum.Prime

/-! # The odd-base unit class away from 17 -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddDescent

open NumberField SeventeenTraceField SeventeenReduction SeventeenUnitSieve
open SeventeenGlobalUnits SeventeenEvenDescent SeventeenSplitClasses

/-- At 101 neither equal nonzero bases nor their seventeenth powers can
simultaneously have sums that are fifth powers. -/
private theorem different_at_101 {a b c u : ℤ} (hab : IsCoprime a b)
    (hs : a+b=u^5) (he : a^17+b^17=c^5) : ¬ (101:ℤ) ∣ a-b := by
  intro hd
  have eqb : (a:F) = b := sub_eq_zero.mp (by simpa using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 101).mpr hd)
  have ha : (a:F) ≠ 0 := by
    intro hz
    obtain ⟨x,y,hxy⟩ := hab.map (Int.castRingHom F)
    change x*(a:F)+y*(b:F)=1 at hxy
    rw [← eqb,hz] at hxy
    norm_num at hxy
  have hs' : (a:F)+(a:F)=(u:F)^5 := by
    simpa only [Int.cast_add,Int.cast_pow,← eqb] using congrArg (fun n : ℤ => (n:F)) hs
  have he' : (a:F)^17+(a:F)^17=(c:F)^5 := by
    simpa only [Int.cast_add,Int.cast_pow,← eqb] using congrArg (fun n : ℤ => (n:F)) he
  let ok (x : F) : Prop := x^20 = 0 ∨ x^20 = 1
  have fifth : ∀ x : F, ok (x^5) := by decide +kernel
  have test : ∀ x : F, x ≠ 0 → ok (x+x) → ¬ ok (x^17+x^17) := by decide +kernel
  exact test a ha (hs' ▸ fifth _) (he' ▸ fifth _)

/-- The sum is divisible by 101 and 271. The integral factor belongs to the
class represented by the product of all seven circular units. -/
theorem odd_descent {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    (27371:ℤ) ∣ a+b ∧ ∃ w : 𝓞 K, (a:𝓞 K)^2+(b:𝓞 K)^2+integralTrace*(a*b) =
      (∏ i : Fin 7, circular integralTrace i)*w^5 := by
  obtain ⟨hab,e,w,hw⟩ := represented_factor hg he h17
  have hp : Prime (17:ℤ) := by norm_num
  obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17) hab (hp.coprime_iff_not_dvd.mpr h17).symm he
  rcases integer_word_classes hab e w hw with ⟨rfl,_⟩ | ⟨_,hd⟩ | ⟨rfl,hd⟩
  · exact (odd_not_fifth hodd w (by simpa using hw)).elim
  · exact (different_at_101 hab hu he ((by decide : (101:ℤ) ∣ 27371).trans hd)).elim
  · exact ⟨hd,w,by simpa only [show (1 : ZMod 5).val = 1 by decide, pow_one] using hw⟩

/-- The sum and the right-hand base both inherit the auxiliary prime divisors:
the sum is a fifth power and its fifth root divides c. -/
theorem odd_sum_fifth {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    ∃ u v : ℤ, a+b = u^5 ∧ c = u*v ∧ (54742:ℤ) ∣ u ∧
      SeventeenFactorDescent.cofactor (a^2+b^2) (a*b) = v^5 := by
  have hab := (represented_factor hg he h17).1
  have hp : Prime (17:ℤ) := by norm_num
  obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17) hab (hp.coprime_iff_not_dvd.mpr h17).symm he
  have hs : a+b ≠ 0 := fun h => h17 (h ▸ dvd_zero _)
  let V := SeventeenFactorDescent.cofactor (a^2+b^2) (a*b)
  have hprod : (a+b)*V = c^5 := by rw [← he]; dsimp [V, SeventeenFactorDescent.cofactor]; ring
  obtain ⟨v,hv⟩ := (Int.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp
    (show u^5 ∣ c^5 from ⟨V,by rwa [← hu,eq_comm]⟩)
  have hd := (odd_descent hg he h17 hodd).1
  have h2 : (2:ℤ) ∣ a+b := by
    have h := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 2).mp hodd
    have hz := (show ∀ x y : ZMod 2, x*y ≠ 0 → x+y=0 by decide) a b (by simpa using h)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using hz)
  have prime_dvd {q : ℤ} (hq : Prime q) (hh : q ∣ a+b) : q ∣ u := hq.dvd_of_dvd_pow (hu ▸ hh)
  have h101 := prime_dvd (by norm_num : Prime (101:ℤ)) ((by decide : (101:ℤ) ∣ 27371).trans hd)
  have h271 := prime_dvd (by norm_num : Prime (271:ℤ)) ((by decide : (271:ℤ) ∣ 27371).trans hd)
  have haux : (27371:ℤ) ∣ u := (show IsCoprime (101:ℤ) 271 by decide).mul_dvd h101 h271
  refine ⟨u,v,hu,hv,(show IsCoprime (2:ℤ) 27371 by decide).mul_dvd
    (prime_dvd (by norm_num) h2) haux, mul_left_cancel₀ hs ?_⟩
  simpa only [hv,mul_pow,← hu] using hprod

end Proofs.Beal.SeventeenOddDescent
