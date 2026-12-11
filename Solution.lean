module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Proofs.Beal.Seventeen

public section

/-!
# Proof of the (17, 17, 5) statements

Comparator checks that the theorems below have exactly the statements in `Challenge.lean` and use
only `propext`, `Quot.sound` and `Classical.choice`. The proof development is `Proofs/Beal/`; its
last steps are `Proofs.Beal.Seventeen.common_divisor` and `Proofs.Beal.Seventeen.integer_excluded`.
-/

theorem SeventeenSeventeenFive.beal {A B C : ℕ} :
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A ^ 17 + B ^ 17 = C ^ 5 → 1 < Finset.gcd {A, B, C} id :=
  Proofs.Beal.Seventeen.common_divisor

theorem SeventeenSeventeenFive.no_primitive_solution {a b c : ℤ} :
    a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ 17 + b ^ 17 ≠ c ^ 5 :=
  Proofs.Beal.Seventeen.integer_excluded
