module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

public section

/-!
# The Beal equation A¹⁷ + B¹⁷ = C⁵

This is the statement a reader should audit. It uses only natural-number and integer arithmetic,
`Finset.gcd` and `Int.gcd`, with no definitions from the proof development.

`beal` is the Beal conjecture as stated in Google DeepMind's formal-conjectures
(`BealConjecture.bealConjecture`, file `FormalConjectures/Wikipedia/BealConjecture.lean`) with the
exponents fixed to x = 17, y = 17, z = 5. `no_primitive_solution` is the stronger signed theorem:
it rules out every nonzero primitive integer solution, whatever the signs.
-/

/-- **Beal's conjecture for the exponents (17, 17, 5).** If A, B, C are positive integers with
A¹⁷ + B¹⁷ = C⁵, then A, B and C have a common divisor greater than 1. -/
theorem SeventeenSeventeenFive.beal {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 5 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **No primitive solutions.** The equation a¹⁷ + b¹⁷ = c⁵ has no solution in integers with
abc ≠ 0 and gcd(a, b, c) = 1. -/
theorem SeventeenSeventeenFive.no_primitive_solution {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 5 := by
  sorry
