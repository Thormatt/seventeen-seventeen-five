module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Proofs.Beal.SeventeenRamifiedTangent
import Mathlib.Tactic

/-! # A finite character separating the ramified tangent from global unit classes

In the ring of integers at 5 reduced modulo (ξ₅−1)⁵, put π=ξ₅−1.
Writing a logarithm as aπ+bπ²+cπ³+5d, the map (a,b,c,d) ↦ a−c−d
is invariant under ξ₅ ↦ ξ₅⁻¹. This tests the measured tangent already in
the finite quotient. The global Jacobian descent is a separate input.
-/

@[expose] public section
namespace Proofs.Beal.SeventeenKummerSeparation

section Truncation

variable {R : Type*} [CommRing R]

/-- The translated fifth cyclotomic equation in the truncated ring. -/
theorem cyclotomic_truncation (π : R) (h5 : 5*π = 0)
    (hΦ : π^4 + 5*π^3 + 10*π^2 + 10*π + 5 = 0) : π^4 = -5 ∧ π^5 = 0 := by
  constructor <;> grind

def log4 (x : R) : R := x + 2*x^2 + 2*x^3 + x^4

/-- In this nilpotent ideal the coefficients of log(1+x) through degree four
can be read modulo five. Multiplication of units becomes addition. -/
theorem log4_mul (π a b : R) (h5 : 5*π = 0) (hπ : π^5 = 0) :
    log4 ((1+π*a)*(1+π*b)-1) = log4 (π*a) + log4 (π*b) := by
  unfold log4
  grind

/-- A fifth power of a principal unit maps to the identity modulo π⁵. -/
theorem principal_fifth (π a : R) (h5 : 5*π = 0) (hπ : π^5 = 0) :
    (1+π*a)^5 = 1 := by
  grind

def expansion (π a b c d : R) : R := a*π + b*π^2 + c*π^3 + 5*d

def inverseParameter (π : R) : R := -π + π^2 - π^3 + π^4

theorem inverse_parameter (π : R) (hπ : π^5 = 0) :
    (1+π)*(1+inverseParameter π) = 1 := by
  unfold inverseParameter
  linear_combination hπ

/-- Change of the four coefficients under inversion of ξ₅. The fourth coordinate
is the coefficient of 5 rather than that of π⁴. -/
theorem inversion_layers (π a b c d : R) (hπ : π^5 = 0) (h4 : π^4 = -5) :
    expansion (inverseParameter π) a b c d =
      expansion π (-a) (a+b) (-a-2*b-c) (d-a-3*b-3*c) := by
  unfold expansion inverseParameter
  grind

end Truncation

/-- Inversion of the fifth root takes each explicit unit to its inverse times
a root of order dividing 17. Raising to 5¹⁶−1 removes this factor. -/
theorem conjugate_unit_product {L : Type*} [Field L] (r v : L)
    (hr : r ≠ 0) (hv : v ≠ 0) (h₁ : 1-r⁻¹*v ≠ 0) (h₂ : 1-r⁻¹*v⁻¹ ≠ 0) :
    ((1-r*v)/(1-r⁻¹*v)) * ((1-r*v⁻¹)/(1-r⁻¹*v⁻¹)) = r^2 := by
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h₁ h₂)]
  field_simp [hr, hv]
  ring

theorem killed_after_normalization {L : Type*} [CommMonoid L] (u v r : L)
    (h : u * v = r^2) (hr : r^17 = 1) :
    u^(5^16-1 : ℕ) * v^(5^16-1 : ℕ) = 1 := by
  rw [← mul_pow, h, ← pow_mul]
  obtain ⟨n, hn⟩ : 17 ∣ 2 * (5^16-1 : ℕ) := by decide
  rw [hn, pow_mul, hr, one_pow]

/-- Apply the formula to any one residue-field coefficient. -/
def character (a c d : ZMod 5) : ZMod 5 := a-c-d

theorem character_invariant (a b c d : ZMod 5) :
    character (-a) (-a-2*b-c) (d-a-3*b-3*c) = character a c d := by
  unfold character
  decide +revert

/-- The character kills every anti-invariant logarithm. -/
theorem anti_invariant_zero (a b c d : ZMod 5)
    (hc : -a-2*b-c = -c) (hd : d-a-3*b-3*c = -d) :
    character a c d = 0 := by
  decide +revert

/-- The constant residue coefficient of the measured unramified tangent is 4,
so its image is 1. Every nonzero prime-field multiple is detected. -/
theorem detects_ramified_tangent (s : ZMod 5) :
    let v := ((List.range 16).foldl (fun n i => n +
      SeventeenRamifiedTangent.weights[i]! *
      SeventeenRamifiedTangent.limb SeventeenRamifiedTangent.chars[i]! 0) 0) % 5
    character 0 0 (s * (v : ZMod 5)) = s := by
  dsimp only
  rw [SeventeenRamifiedTangent.tangent_certificate.2.2]
  decide +revert

end Proofs.Beal.SeventeenKummerSeparation
