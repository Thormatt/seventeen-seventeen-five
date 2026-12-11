module

public import Proofs.Beal.SeventeenClassConditional
public import Mathlib.NumberTheory.NumberField.ClassNumber
import all Proofs.Beal.SeventeenClassCriterion
import Mathlib.Tactic

/-! # The exponent-17 equation from the class number of the conductor-85 field -/

@[expose] public section
namespace Proofs.Beal.SeventeenClassNumber

open NumberField SeventeenConductorSupport SeventeenDescentIdeal SeventeenStickelberger
open SeventeenClassCriterion

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- When 25 does not divide the group order, an element of order five
generates the entire subgroup killed by five. -/
private theorem fifth_is_power {C : Type*} [CommGroup C] [Finite C]
    (small : ¬25 ∣ Nat.card C) {x y : C} (ox : orderOf x = 5) (hy : y^5 = 1) :
    ∃ n : ℕ, x^n = y := by
  let H := Subgroup.zpowers x
  have hc : Nat.card H = 5 := (Nat.card_zpowers x).trans ox
  have hi : ¬5 ∣ H.index := by
    rintro ⟨k, hk⟩
    apply small
    refine ⟨k, ?_⟩
    rw [← H.card_mul_index, hc, hk]
    ring
  let f := QuotientGroup.mk' H
  have hq : f y = 1 := by
    by_contra ne
    have oq : orderOf (f y) = 5 := orderOf_eq_prime (by rw [← map_pow, hy, map_one]) ne
    apply hi
    rw [Subgroup.index_eq_card, ← oq]
    exact orderOf_dvd_natCard _
  exact mem_powers_iff_mem_zpowers.mpr ((QuotientGroup.eq_one_iff (N := H) y).mp hq)

private def six : G := ⟨6, 71, by decide, by decide⟩

private theorem map_class_eq (g : G) {I J : FIˣ}
    (same : ClassGroup.mk E I = ClassGroup.mk E J) :
    ClassGroup.mk E (onUnitIdeal g I) = ClassGroup.mk E (onUnitIdeal g J) := by
  have principal : ClassGroup.mk E (I / J) = 1 := by rw [map_div, same, div_self']
  have mapped := SeventeenClassCriterion.map_trivial g principal
  rwa [map_div, map_div, div_eq_one] at mapped

/-- The automorphism at 16 is the eighth power of the one at 6. On a
cyclic five-subgroup this eighth power cannot invert a nontrivial class. -/
theorem criterion_of_not_dvd (small : ¬25 ∣ classNumber E) : NoInvertedFiveTorsion := by
  intro I fifth inverted
  by_contra ne
  let x := ClassGroup.mk E I
  have ox : orderOf x = 5 := orderOf_eq_prime fifth ne
  have smallCard : ¬25 ∣ Nat.card (ClassGroup O) := by
    simpa only [Nat.card_eq_fintype_card, classNumber] using small
  have mapped : ClassGroup.mk E (onUnitIdeal six I)^5 = 1 := by
    rw [← map_pow, ← map_pow]
    exact SeventeenClassCriterion.map_trivial six (I := I^5) (by rw [map_pow, fifth])
  obtain ⟨n, step⟩ := fifth_is_power smallCard ox mapped
  have iter (k : ℕ) : ClassGroup.mk E (onUnitIdeal (six^k) I) = x^(n^k) := by
    induction k with
    | zero => simp only [pow_zero, SeventeenClassCriterion.one_ideal, pow_one, x]
    | succ k ih =>
      rw [pow_succ' six k, SeventeenClassCriterion.comp_ideal]
      have same : ClassGroup.mk E (onUnitIdeal (six^k) I) = ClassGroup.mk E (I^(n^k)) := by
        rwa [map_pow]
      rw [map_class_eq six same, map_pow, map_pow, ← step, ← pow_mul, pow_succ' n k]
  have eight := iter 8
  rw [show six^8 = exponent by decide, inverted] at eight
  have ann : x^(n^8+1) = 1 := by rw [pow_succ, ← eight]; exact inv_mul_cancel _
  have hd : 5 ∣ n^8+1 := ox ▸ orderOf_dvd_iff_pow_eq_one.mpr ann
  have hz := (ZMod.natCast_eq_zero_iff (n^8+1) 5).mpr hd
  push_cast at hz
  exact (by decide : ∀ r : ZMod 5, r^8+1 ≠ 0) n hz

/-- Masley's relative class number and Miller's real class number together
supply the displayed absolute class number in the literature. -/
theorem criterion_of_class_number (h : classNumber (CyclotomicField 85 ℚ) = 6205) :
    NoInvertedFiveTorsion :=
  criterion_of_not_dvd (by rw [h]; decide)

/-- All nonzero primitive integer solutions of the full signature are excluded
from the single numerical class-number equality. -/
theorem integer_excluded (h : classNumber (CyclotomicField 85 ℚ) = 6205)
    {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17+b^17 ≠ c^5 :=
  SeventeenClassConditional.integer_excluded (criterion_of_class_number h) nz prim

/-- The fixed-exponent instance of the positive-natural Beal statement. -/
theorem common_divisor (h : classNumber (CyclotomicField 85 ℚ) = 6205)
    {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (eq : A^17+B^17 = C^5) :
    1 < Finset.gcd {A, B, C} id :=
  SeventeenClassConditional.common_divisor (criterion_of_class_number h) ha hb hc eq

end Proofs.Beal.SeventeenClassNumber
