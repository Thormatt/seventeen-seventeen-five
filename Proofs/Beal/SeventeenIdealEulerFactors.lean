module

public import Proofs.Beal.SeventeenConductorSupport
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Prime-ideal Euler factors of the conductor-85 cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.SeventeenIdealEulerFactors

open Ideal NumberField SeventeenConductorSupport
open scoped Classical
noncomputable section

abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver O
local instance overFintype (p : ℕ) : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype
private local instance galois : IsGalois ℚ E := IsCyclotomicExtension.isGalois {85} ℚ E

/-- The prime-to-p part of 85 determines the residue degree. -/
def degree (p : ℕ) : ℕ :=
  if p = 5 then 16 else if p = 17 then 4 else orderOf (p : ZMod 85)

/-- The size of the inertia subgroup at p. -/
def ramification (p : ℕ) : ℕ := if p = 5 then 4 else if p = 17 then 16 else 1

private theorem order_five : orderOf (5 : ZMod 17) = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) (by decide) (by decide)
private theorem order_seventeen : orderOf (17 : ZMod 5) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- Both splitting invariants concern the prime ideal (p) of ℤ. -/
theorem splitting (p : ℕ) [hp : Fact p.Prime] :
    (span {(p:ℤ)}).inertiaDegIn O = degree p ∧
    (span {(p:ℤ)}).ramificationIdxIn O = ramification p := by
  by_cases h5 : p=5
  · subst p
    constructor
    · simpa [degree, order_five] using
        IsCyclotomicExtension.Rat.inertiaDegIn_eq 85 E (p:=5) (m:=17) (k:=0) (by decide) (by decide)
    · simpa [ramification] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 85 E (p:=5) (m:=17) (k:=0) (by decide) (by decide)
  by_cases h17 : p=17
  · subst p
    constructor
    · simpa [degree, order_seventeen] using
        IsCyclotomicExtension.Rat.inertiaDegIn_eq 85 E (p:=17) (m:=5) (k:=0) (by decide) (by decide)
    · simpa [ramification] using
        IsCyclotomicExtension.Rat.ramificationIdxIn_eq 85 E (p:=17) (m:=5) (k:=0) (by decide) (by decide)
  have cop : ¬p ∣ 85 := by
    intro h
    rcases hp.out.dvd_mul.mp (show p ∣ 5*17 from h) with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h17 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  simpa [degree, ramification, h5, h17] using
    And.intro (IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p E (m:=85) cop)
      (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E (m:=85) cop)

/-- The factor exponent is the cardinality of the set of prime ideals above p. -/
theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove p).ncard = 64 / (ramification p * degree p) := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) O Gal(E/ℚ)
  rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 85 E,
    (splitting p).1, (splitting p).2] at h
  change (primesAbove p).ncard * (ramification p * degree p) = 64 at h
  exact Nat.eq_div_of_mul_eq_right (fun zero => by simp [zero] at h) ((mul_comm ..).trans h)

theorem prime_norm (p : ℕ) [Fact p.Prime] (P : primesAbove p) :
    Ideal.absNorm P.1 = p ^ degree p := by
  have := P.2.1
  have := P.2.2
  rw [←Ideal.pow_inertiaDeg p P.1,
    ←Ideal.inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal(E/ℚ), (splitting p).1]

/-- Euler denominator indexed by actual primes, with their actual norms. -/
def denominator (p : ℕ) (s : ℝ) : ℝ :=
  ∏ P : primesAbove p, (1 - (Ideal.absNorm P.1 : ℝ)^(-s))

theorem denominator_eq (p : ℕ) [Fact p.Prime] (s : ℝ) :
    denominator p s = (1 - ((p:ℝ)^(-s))^(degree p)) ^ (64 / (ramification p * degree p)) := by
  have normTerm (P : primesAbove p) : (Ideal.absNorm P.1 : ℝ)^(-s) = ((p:ℝ)^(-s))^(degree p) := by
    rw [prime_norm, Nat.cast_pow, ←Real.rpow_natCast_mul (by positivity),
      ←Real.rpow_mul_natCast (by positivity), mul_comm]
  simp only [denominator, normTerm, Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard,
    prime_count]

theorem ramified_denominators (s : ℝ) :
    denominator 5 s = 1 - ((5:ℝ)^(-s))^16 ∧
    denominator 17 s = 1 - ((17:ℝ)^(-s))^4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  constructor <;> rw [denominator_eq] <;> norm_num [degree, ramification]

theorem unramified_denominator (p : ℕ) [Fact p.Prime] (h5 : p≠5) (h17 : p≠17) (s : ℝ) :
    denominator p s = (1 - ((p:ℝ)^(-s))^orderOf (p : ZMod 85)) ^ (64 / orderOf (p : ZMod 85)) := by
  simpa [degree,ramification,h5,h17] using denominator_eq p s

end
end Proofs.Beal.SeventeenIdealEulerFactors
