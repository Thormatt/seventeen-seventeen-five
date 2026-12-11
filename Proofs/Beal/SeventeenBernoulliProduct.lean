module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
/-! # Finite character products for the conductor-85 class number calculation

The discrete logarithms below use 2 modulo 5 and 3 modulo 17. The index `i`
enumerates the characters whose two exponents have opposite parity.
-/
@[expose] public section
namespace Proofs.Beal.SeventeenBernoulliProduct

def logFive (a : ℕ) : ℕ := #[0,0,1,3,2][a%5]!
def logSeventeen (a : ℕ) : ℕ := #[0,0,14,1,12,5,15,11,10,2,3,7,13,4,9,6,8][a%17]!

theorem discrete_logs :
    (∀ a : Fin 5, a ≠ 0 → 2^(logFive a.val)%5 = a.val) ∧
    (∀ a : Fin 17, a ≠ 0 → 3^(logSeventeen a.val)%17 = a.val) := by decide

def first (i : ℕ) := i/8
def second (i : ℕ) := 2*(i%8)+1-(first i)%2

theorem odd_parameters (s : Fin 4) (t : Fin 16) :
    (s.val+t.val)%2=1 ↔ ∃! i : Fin 32, first i.val=s.val ∧ second i.val=t.val := by
  revert s t
  unfold ExistsUnique
  decide +kernel

def conductor (i : ℕ) := (if first i=0 then 1 else 5)*(if second i=0 then 1 else 17)
def exponentAt (i a : ℕ) := (4*first i*logFive a+second i*logSeventeen a)%16

/-- The usual primitive first generalized Bernoulli sums, with the character
written in the chosen primitive sixteenth root. -/
def bernoulli {K : Type*} [Field K] (z : K) (i : ℕ) : K :=
  ((List.range (conductor i)).map fun a =>
    if a.Coprime (conductor i) then (a:K)*z^(exponentAt i a) else 0).sum / (conductor i:K)

/-- Coordinates on the powers 1,z,…,z⁷ with z⁸ = −1. -/
private structure Coeff where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
deriving DecidableEq, Inhabited

private def constant (n : ℤ) : Coeff := ⟨n,0,0,0,0,0,0,0⟩
private def shift (v : Coeff) : Coeff := ⟨-v.c7,v.c0,v.c1,v.c2,v.c3,v.c4,v.c5,v.c6⟩
private def add (u v : Coeff) : Coeff :=
  ⟨u.c0+v.c0,u.c1+v.c1,u.c2+v.c2,u.c3+v.c3,u.c4+v.c4,u.c5+v.c5,u.c6+v.c6,u.c7+v.c7⟩
private def scale (a : ℤ) (v : Coeff) : Coeff :=
  ⟨a*v.c0,a*v.c1,a*v.c2,a*v.c3,a*v.c4,a*v.c5,a*v.c6,a*v.c7⟩

private def value {K : Type*} [Field K] (z : K) (u : Coeff) : K :=
  u.c0+u.c1*z+u.c2*z^2+u.c3*z^3+u.c4*z^4+u.c5*z^5+u.c6*z^6+u.c7*z^7

variable {K : Type*} [Field K] (z : K)

private theorem value_constant (n : ℤ) : value z (constant n) = n := by simp [value,constant]
private theorem value_add (u v : Coeff) : value z (add u v) = value z u + value z v := by
  simp only [value,add,Int.cast_add]
  ring
private theorem value_scale (a : ℤ) (v : Coeff) : value z (scale a v) = a*value z v := by
  simp only [scale,value,Int.cast_mul]
  ring
private theorem value_shift (hz : z^8 = -1) (v : Coeff) : value z (shift v) = z*value z v := by
  simp only [shift,value,Int.cast_neg]
  linear_combination -(v.c7:K)*hz

private def monomial : ℕ → ℤ → Coeff
  | 0, a => constant a
  | n+1, a => shift (monomial n a)

private theorem value_monomial (hz : z^8 = -1) (n : ℕ) (a : ℤ) :
    value z (monomial n a) = a*z^n := by
  induction n with
  | zero => simp [monomial,value_constant]
  | succ n ih => rw [monomial,value_shift z hz,ih,pow_succ]; ring

private def times (b : Coeff) : List ℤ → Coeff
  | [] => constant 0
  | x::xs => add (scale x b) (shift (times b xs))

private def mul (a b : Coeff) := times b [a.c0,a.c1,a.c2,a.c3,a.c4,a.c5,a.c6,a.c7]

private theorem value_mul (hz : z^8 = -1) (a b : Coeff) :
    value z (mul a b) = value z a * value z b := by
  simp only [mul,times,value_add,value_shift z hz,value_constant,value_scale,Int.cast_zero]
  unfold value
  ring

private def numerator (i : ℕ) := ((List.range (conductor i)).map fun a =>
  if a.Coprime (conductor i) then monomial (exponentAt i a) (a:ℤ) else constant 0).foldr add (constant 0)

private theorem value_sum (xs : List Coeff) :
    value z (xs.foldr add (constant 0)) = (xs.map (value z)).sum := by
  induction xs with
  | nil => simp [value_constant]
  | cons _ _ ih => simp [value_add,ih]

private theorem bernoulli_eq (hz : z^8 = -1) (i : ℕ) :
    bernoulli z i = value z (numerator i) / (conductor i:K) := by
  simp only [bernoulli,numerator,value_sum,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro a _
  split <;> simp [value_monomial z hz,value_constant]

private def rows : Array Coeff := #[
  ⟨-15,-11,1,3,9,-7,13,5⟩,
  ⟨-15,-3,13,-11,-9,5,1,7⟩,
  ⟨-15,7,-1,5,9,-11,-13,-3⟩,
  ⟨-15,5,-13,-7,-9,3,-1,-11⟩,
  ⟨-15,11,1,-3,9,7,13,-5⟩,
  ⟨-15,3,13,11,-9,-5,1,-7⟩,
  ⟨-15,-7,-1,-5,9,11,-13,3⟩,
  ⟨-15,-5,-13,7,-9,-3,-1,11⟩,
  ⟨-3,0,0,0,-1,0,0,0⟩,
  ⟨-340,0,170,0,0,0,340,0⟩,
  ⟨-170,0,0,0,340,0,0,0⟩,
  ⟨0,0,0,0,0,0,-170,0⟩,
  ⟨0,0,0,0,170,0,0,0⟩,
  ⟨-340,0,-170,0,0,0,-340,0⟩,
  ⟨-170,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,170,0⟩,
  ⟨0,170,-170,0,170,0,0,0⟩,
  ⟨0,0,0,170,-170,0,-170,0⟩,
  ⟨0,0,170,0,170,170,0,0⟩,
  ⟨0,0,0,0,-170,0,170,170⟩,
  ⟨0,-170,-170,0,170,0,0,0⟩,
  ⟨0,0,0,-170,-170,0,-170,0⟩,
  ⟨0,0,170,0,170,-170,0,0⟩,
  ⟨0,0,0,0,-170,0,170,-170⟩,
  ⟨-3,0,0,0,1,0,0,0⟩,
  ⟨0,0,-170,0,0,0,0,0⟩,
  ⟨-170,0,0,0,0,0,0,0⟩,
  ⟨-340,0,340,0,0,0,170,0⟩,
  ⟨0,0,0,0,-170,0,0,0⟩,
  ⟨0,0,170,0,0,0,0,0⟩,
  ⟨-170,0,0,0,-340,0,0,0⟩,
  ⟨-340,0,-340,0,0,0,-170,0⟩]

private theorem rows_correct : ∀ i : Fin 32, numerator i.val = rows[i.val]! := by decide +kernel

private def product (xs : List Coeff) := xs.foldr mul (constant 1)

private theorem value_product (hz : z^8 = -1) (xs : List Coeff) :
    value z (product xs) = (xs.map (value z)).prod := by
  induction xs with
  | nil => simp [product,value_constant]
  | cons a xs ih =>
    simpa only [product,List.foldr_cons,value_mul z hz,List.map_cons,List.prod_cons] using
      (congrArg (value z a * ·) ih)

private def numerators := (List.finRange 32).map fun i => rows[i.val]!
private def denominator := ((List.finRange 32).map fun i => conductor i.val).prod

private theorem finite_product : product numerators = constant (73 * 2^30 * (denominator:ℤ)) := by
  decide +kernel

/-- Exact product over all 32 odd characters, using their primitive conductors. -/
theorem odd_product [CharZero K] (hz : z^8 = -1) :
    ((List.finRange 32).map fun i => bernoulli z i.val).prod = 73 * 2^30 := by
  have eq (xs : List (Fin 32)) :
      (xs.map fun i => bernoulli z i.val).prod =
        (xs.map fun i => value z rows[i.val]!).prod / ((xs.map fun i => conductor i.val).prod:ℕ) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.prod_cons,bernoulli_eq z hz,rows_correct a,ih]
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
      ring
  rw [eq]
  have ev := value_product z hz numerators
  simp only [numerators,List.map_map,Function.comp_def] at ev
  rw [← ev]
  change value z (product numerators) / (denominator:K) = _
  rw [finite_product,value_constant]
  have hd : denominator ≠ 0 := by decide
  change _ / (denominator:K) = _
  push_cast
  field_simp
  norm_num

/-- Euler factors for the seven nontrivial even characters of conductor 17
at 5 and the one of conductor 5 at 17. The discrete logarithms give
χ(5) = z^(10k) and χ(17) = z^8. -/
theorem even_correction (hz : z^8 = -1) :
    (1-z^8)*((List.range 7).map fun i => 1-z^((10*(i+1))%16)).prod = 16 := by
  have transform (xs : List ℕ) :
      ((xs.map fun i => 1-z^((10*(i+1))%16)).prod) =
      value z (product (xs.map fun i => add (constant 1) (monomial ((10*(i+1))%16) (-1)))) := by
    rw [value_product z hz,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [value_add,value_constant,value_monomial z hz,sub_eq_add_neg]
  have eight : product ((List.range 7).map fun i =>
      add (constant 1) (monomial ((10*(i+1))%16) (-1))) = constant 8 := by decide +kernel
  rw [transform,eight,value_constant,hz]
  norm_num

end Proofs.Beal.SeventeenBernoulliProduct
