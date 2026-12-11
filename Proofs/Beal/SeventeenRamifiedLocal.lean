module

public import Proofs.Beal.SeventeenRamifiedSieve
import Mathlib.Tactic.NormNum.Prime

/-! # Two local restrictions for primitive seventeenth powers

The ramified branch cannot have an even base. Whenever both bases are
units at five, their sum is divisible by five, at either ramification status. -/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedLocal

open SeventeenTraceField SeventeenUnitSieve SeventeenSplitClasses
open SeventeenEvenDescent SeventeenRamifiedDescent SeventeenRamifiedSieve

private theorem residues_nonzero {a b : ℤ} (h : IsCoprime a b)
    (R : Type*) [Field R] : (a:R) ≠ 0 ∨ (b:R) ≠ 0 := by
  by_contra! hh
  obtain ⟨x,y,hxy⟩ := h.map (Int.castRingHom R)
  change x*(a:R)+y*(b:R)=1 at hxy
  simp [hh.1,hh.2] at hxy

private theorem axis_271 {a b u c : ℤ} (hab : IsCoprime a b)
    (hs : a+b=17^4*u^5) (he : a^17+b^17=c^5) (haxis : (a:G)/b=0) : False := by
  have s := congrArg (fun x : ℤ => (x:G)) hs
  have e := congrArg (fun x : ℤ => (x:G)) he
  push_cast at s e
  rw [show (83521:G)=17^4 by decide] at s
  have axis : ∃ v : G, v ≠ 0 ∧ v=17^4*(u:G)^5 ∧ v^17=(c:G)^5 := by
    rcases div_eq_zero_iff.mp haxis with ha | hb
    · exact ⟨b,(residues_nonzero hab G).resolve_left (not_not_intro ha),
        by simpa [ha] using s,by simpa [ha] using e⟩
    · exact ⟨a,(residues_nonzero hab G).resolve_right (not_not_intro hb),
        by simpa [hb] using s,by simpa [hb] using e⟩
  obtain ⟨v,hv,hs',he'⟩ := axis
  have fifth (x : G) : (x^5)^54=0 ∨ (x^5)^54=1 :=
    (show ∀ y : G, (y^5)^54=0 ∨ (y^5)^54=1 by decide +kernel) x
  have check : ∀ x : G, x≠0 → ((x^17)^54=0 ∨ (x^17)^54=1) →
      ¬ ((x/17^4)^54=0 ∨ (x/17^4)^54=1) := by decide +kernel
  apply check v hv (he' ▸ fifth _)
  rw [hs',mul_div_cancel_left₀ _ (by decide : (17:G)^4 ≠ 0)]
  exact fifth _

/-- Any primitive ramified solution has both bases odd, without a
restriction on which base is divisible by five. -/
theorem ramified_odd {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) : ¬ (2:ℤ) ∣ a*b := by
  intro heven
  have hab := SeventeenFactorDescent.coprime_inputs hg he
  obtain ⟨e,w,hw,classes⟩ := scaled_factor_classes hg he hs
  obtain ⟨u,_,hu,_,_,_⟩ := integer_descent hg he hs
  have hscale : (17:ZMod 2)^4 = 1 := by decide
  have hn : ((17^4*a:ℤ):ZMod 2) ≠ 0 ∨ ((17^4*b:ℤ):ZMod 2) ≠ 0 := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hscale, one_mul]
      using residues_nonzero hab (ZMod 2)
  have hd : (2:ℤ) ∣ (17^4*a)*(17^4*b) := by
    rw [show (17:ℤ)^4*a*(17^4*b) = 17^8*(a*b) by ring]
    exact heven.mul_left _
  have hw' : (((17^4*a:ℤ):O)^2+((17^4*b:ℤ):O)^2+integralTrace*
      (((17^4*a:ℤ):O)*((17^4*b:ℤ):O)))=(∏ i,circular integralTrace i ^ (e i).val)*w^5 := by
    push_cast
    linear_combination hw
  obtain ⟨h2,hall⟩ := even_word_at_two hn hd e w hw'
  rcases classes with h | h | h
  · exact axis_271 hab hu he h.2.2
  · exact h2 h.1
  · exact hall h.1

private def good (x : ZMod 25) := x = 0 ∨ x^4 = 1
private instance (x : ZMod 25) : Decidable (good x) := by unfold good; infer_instance

private theorem fifth_good (x : ZMod 25) : good (x^5) :=
  (show ∀ y : ZMod 25, good (y^5) by decide +kernel) x

private theorem five_dvd (x : ℤ) : (5:ZMod 25)*(x:ZMod 25)=0 ↔ (5:ℤ) ∣ x := by
  rw [show (5:ZMod 25)*(x:ZMod 25)=((5*x:ℤ):ZMod 25) by push_cast; rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (5*5:ℤ) ∣ 5*x ↔ _
  exact mul_dvd_mul_iff_left (by decide : (5:ℤ) ≠ 0)

/-- The factorization of the integer sum, in either branch, implies
five divides the sum whenever the two bases are units at five. -/
theorem five_dvd_sum {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) (h5 : ¬ (5:ℤ) ∣ a*b) : (5:ℤ) ∣ a+b := by
  have hsum : good ((a:ZMod 25)+b) ∨ good (6*((a:ZMod 25)+b)) := by
    by_cases hs : (17:ℤ) ∣ a+b
    · obtain ⟨u,_,hu,_,_,_⟩ := integer_descent hg he hs
      have h := congrArg (fun x : ℤ => (x:ZMod 25)) hu
      push_cast at h
      right
      rw [h,← mul_assoc,show (6:ZMod 25)*83521=1 by decide,one_mul]
      exact fifth_good _
    · have hp : Prime (17:ℤ) := by norm_num
      obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17)
        (SeventeenFactorDescent.coprime_inputs hg he) (hp.coprime_iff_not_dvd.mpr hs).symm he
      left
      have h := congrArg (fun x : ℤ => (x:ZMod 25)) hu
      push_cast at h
      rw [h]
      exact fifth_good _
  have e := congrArg (fun x : ℤ => (x:ZMod 25)) he
  push_cast at e
  have test : ∀ x y : ZMod 25, 5*(x*y)≠0 → (good (x+y) ∨ good (6*(x+y))) →
      good (x^17+y^17) → 5*(x+y)=0 := by decide +kernel
  apply (five_dvd _).mp
  simpa only [Int.cast_add] using test a b (by simpa using mt (five_dvd _).mp h5)
    hsum (e ▸ fifth_good _)

end Proofs.Beal.SeventeenRamifiedLocal
