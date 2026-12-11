module

public import Solution

/-! Statement check, run by `repro/reproduce.sh`.

`bealConjecture` below is copied from Google DeepMind's formal-conjectures
(`FormalConjectures/Wikipedia/BealConjecture.lean`, namespace `BealConjecture`). The theorem
`beal_conjecture.variants.seventeen_seventeen_five` keeps its statement word for word, with the
exponents still variables, and adds only the hypotheses x = 17, y = 17, z = 5. It is closed by the
project theorem. The axioms of each declaration are printed below. -/

public section

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-- The Beal conjecture for the exponents (17, 17, 5). -/
theorem beal_conjecture.variants.seventeen_seventeen_five : ∀ {A B C x y z : ℕ},
    x = 17 → y = 17 → z = 5 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact SeventeenSeventeenFive.beal hA hB hC h

end BealConjecture

#print axioms SeventeenSeventeenFive.beal
#print axioms SeventeenSeventeenFive.no_primitive_solution
#print axioms BealConjecture.beal_conjecture.variants.seventeen_seventeen_five
#print axioms Proofs.Beal.Seventeen.common_divisor
#print axioms Proofs.Beal.Seventeen.integer_excluded
#print axioms Proofs.Beal.Seventeen.class_index
