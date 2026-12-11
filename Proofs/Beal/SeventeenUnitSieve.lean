module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two local tests for the (17,17,5) cyclotomic descent

The auxiliary prime 101 splits completely in the real subfield of the 17th
cyclotomic field. For the five twists left by the mod-25 linear test, eight
simultaneous fifth-power equations at 101 force the identity twist and a
zero base modulo 101. The family-level integer argument also applies away from 17.
-/

@[expose] public section

namespace Proofs.Beal.SeventeenUnitSieve

open scoped Matrix

abbrev F := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Away from the exponent, the sum of the two bases is already a fifth power.
The exponent may be any odd integer exponent coprime to the sum. -/
theorem sum_is_fifth {p : ℕ} (hp : Odd p) {a b c : ℤ} (hab : IsCoprime a b)
    (hs : IsCoprime (a+b) (p : ℤ)) (eqn : a^p + b^p = c^5) :
    ∃ u : ℤ, a+b = u^5 := by
  let q := ∑ i ∈ Finset.range p, a^i * (-b)^(p-1-i)
  have hprod : (a+b)*q = c^5 := by
    rw [mul_comm]
    simpa [q, hp.neg_pow, eqn] using geom_sum₂_mul a (-b) p
  have ha : IsCoprime (a+b) a := by simpa using hab.symm.mul_add_left_left 1
  have hq : IsCoprime (a+b) q := by
    apply isRelPrime_iff_isCoprime.mp
    intro d hd hdiv
    apply (hs.mul_right (ha.pow_right (n := p-1))).isUnit_of_dvd' hd
    exact (dvd_geom_sum₂_iff_of_dvd_sub' (n := p) (by simpa using hd : d ∣ a - -b)).mp hdiv
  obtain ⟨hu, _⟩ := Int.eq_pow_of_mul_eq_pow_odd hq (by decide : Odd 5) hprod
  exact hu

private def fifth25 (x : ZMod 25) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 7 ∨ x = 18 ∨ x = 24

private instance (x : ZMod 25) : Decidable (fifth25 x) := by unfold fifth25; infer_instance

private theorem fifth25_pow : ∀ x : ZMod 25, fifth25 (x^5) := by decide +kernel

private theorem periodic25 (x : ZMod 25) (k : ℕ) :
    x^(k+2) = x^(k%20+2) := by
  have start : ∀ y : ZMod 25, y^(2+20) = y^2 := by decide +kernel
  have step (n : ℕ) : x^(2+n*20) = x^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_add, ih, ← pow_add, start]
  calc
    x^(k+2) = x^((2+k/20*20)+k%20) := by congr 1; omega
    _ = x^(k%20+2) := by rw [pow_add, step, ← pow_add, Nat.add_comm]

private theorem lift_test : ∀ r : Fin 20, (r.val+2)%5 ≠ 0 →
    ∀ a b : ZMod 25, 5*(a*b) = 0 → fifth25 (a+b) →
    fifth25 (a^(r.val+2) + b^(r.val+2)) → a*b = 0 := by decide +kernel

/-- In any odd exponent p ≥ 2 prime to 5, one factor of 5 in the product
forces a second whenever the exponent is coprime to the sum of the bases. -/
theorem twentyfive_dvd_product {p : ℕ} (hp : Odd p) (hp2 : 2 ≤ p) (hp5 : p%5 ≠ 0)
    {a b c : ℤ} (hab : IsCoprime a b) (hs : IsCoprime (a+b) (p : ℤ))
    (eqn : a^p+b^p=c^5) (h5 : (5 : ℤ) ∣ a*b) : (25 : ℤ) ∣ a*b := by
  obtain ⟨u, hu⟩ := sum_is_fifth hp hab hs eqn
  let r : Fin 20 := ⟨(p-2)%20, Nat.mod_lt _ (by decide)⟩
  have shift (x : ZMod 25) : x^(r.val+2) = x^p := by
    simpa [r, Nat.sub_add_cancel hp2] using (periodic25 x (p-2)).symm
  have hz : (5 : ZMod 25)*((a : ZMod 25)*b) = 0 := by
    obtain ⟨k,hk⟩ := h5
    have hcast := congrArg (fun n : ℤ => (n : ZMod 25)) hk
    push_cast at hcast
    rw [hcast, ← mul_assoc]
    have h0 : (5 : ZMod 25)*5 = 0 := by decide
    rw [h0, zero_mul]
  have hsum : (a : ZMod 25)+b=(u : ZMod 25)^5 := by
    simpa using congrArg (fun n : ℤ => (n : ZMod 25)) hu
  have he : (a : ZMod 25)^p+(b : ZMod 25)^p=(c : ZMod 25)^5 := by
    simpa using congrArg (fun n : ℤ => (n : ZMod 25)) eqn
  have hr : (r.val+2)%5 ≠ 0 := by dsimp [r]; omega
  have test := lift_test r hr a b hz (hsum ▸ fifth25_pow _) (by rw [shift, shift, he]; exact fifth25_pow _)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 25).mp (by push_cast; exact test)

/-- In the 170-divisible branch of the original primitive integer equation, the
product is in fact divisible by 850. This uses no number-field hypotheses. -/
theorem seventeen_branch {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (eqn : a^17+b^17 = c^5) (h170 : (170 : ℤ) ∣ a*b) : (850 : ℤ) ∣ a*b := by
  have hd : (Int.gcd a b : ℤ) ∣ c^5 := by
    rw [← eqn]
    exact dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_right.isUnit_of_dvd hd
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu)))
  have hp : Prime (17 : ℤ) := by norm_num; decide
  have hs : ¬ (17 : ℤ) ∣ a+b := by
    intro h
    rcases hp.dvd_mul.mp ((by decide : (17 : ℤ) ∣ 170).trans h170) with ha | hb
    · exact hp.not_isUnit (hab.isUnit_of_dvd' ha (by simpa using dvd_sub h ha))
    · exact hp.not_isUnit (hab.isUnit_of_dvd' (by simpa using dvd_sub h hb) hb)
  have h25 := twentyfive_dvd_product (p := 17) (by decide) (by decide) (by decide) hab
    (hp.coprime_iff_not_dvd.mpr hs).symm eqn ((by decide : (5 : ℤ) ∣ 170).trans h170)
  exact (show IsCoprime (34 : ℤ) 25 by decide).mul_dvd ((by decide : (34 : ℤ) ∣ 170).trans h170) h25

/-- Real cyclotomic traces at the eight embeddings modulo 101. -/
def trace (j : Fin 8) : F := ([4, 14, 17, 52, 62, 76, 85, 93] : List F).get j

/-- Real circular units, in order of indices 2 through 8, reduced at a trace. -/
def circular {R : Type*} [CommRing R] (t : R) (j : Fin 7) : R :=
  ([-t^7-t^6+6*t^5+5*t^4-10*t^3-6*t^2+4*t+1, t+1,
    -t^6-t^5+5*t^4+4*t^3-6*t^2-3*t+1, t^2+t-1,
    -t^5-t^4+4*t^3+3*t^2-3*t-1, t^3+t^2-2*t-1,
    -t^4-t^3+3*t^2+2*t-1] : List R).get j

def kernelExponent (j : Fin 7) : ℕ := ([1,3,4,3,2,2,1] : List ℕ).get j

/-- Rows are the coefficients of 1,t,…,t⁷ in the seven mod-25 characters.
Each column is (unit^(5^8-1) - 1)/5 modulo 5 in that power basis. -/
def characters : Matrix (Fin 8) (Fin 7) (ZMod 5) :=
  !![1,1,0,3,0,1,0; 3,0,4,1,2,1,2; 4,2,2,0,1,3,4; 1,0,2,0,1,2,0;
     0,2,3,1,3,2,4; 4,3,3,2,0,4,1; 1,4,1,3,2,4,2; 0,2,3,2,1,2,0]

def traceRelation {R : Type*} [CommRing R] (t : R) : R :=
  t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1

theorem trace_roots : ∀ j : Fin 8, traceRelation (trace j) = 0 := by decide +kernel

namespace Mod25

structure Coords where
  c0 : ZMod 25
  c1 : ZMod 25
  c2 : ZMod 25
  c3 : ZMod 25
  c4 : ZMod 25
  c5 : ZMod 25
  c6 : ZMod 25
  c7 : ZMod 25
  deriving DecidableEq

def one : Coords :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

def add (x y : Coords) : Coords :=
  ⟨x.c0+y.c0, x.c1+y.c1, x.c2+y.c2, x.c3+y.c3, x.c4+y.c4, x.c5+y.c5, x.c6+y.c6, x.c7+y.c7⟩

def scale (a : ZMod 25) (x : Coords) : Coords :=
  ⟨a*x.c0, a*x.c1, a*x.c2, a*x.c3, a*x.c4, a*x.c5, a*x.c6, a*x.c7⟩

/-- Multiply by t and use the monic trace relation to reduce its eighth power. -/
def shift (x : Coords) : Coords :=
  ⟨-x.c7, x.c0+4*x.c7, x.c1+10*x.c7, x.c2-10*x.c7, x.c3-15*x.c7, x.c4+6*x.c7, x.c5+7*x.c7, x.c6-x.c7⟩

def mul (x y : Coords) : Coords :=
  add (scale x.c0 y) (shift (
    add (scale x.c1 y) (shift (
    add (scale x.c2 y) (shift (
    add (scale x.c3 y) (shift (
    add (scale x.c4 y) (shift (
    add (scale x.c5 y) (shift (
    add (scale x.c6 y) (shift (scale x.c7 y))))))))))))))

def power (x : Coords) : List Bool → Coords
  | [] => one
  | bit :: rest =>
    let previous := power x rest
    let square := mul previous previous
    if bit then mul x square else square

def exponent : List Bool → ℕ
  | [] => 0
  | bit :: rest => (if bit then 1 else 0) + 2 * exponent rest

section
variable {R : Type*} [CommRing R] [Algebra (ZMod 25) R] (t : R)

def eval (x : Coords) : R :=
  let f := algebraMap (ZMod 25) R
  f x.c0 + f x.c1*t + f x.c2*t^2 + f x.c3*t^3 + f x.c4*t^4 +
    f x.c5*t^5 + f x.c6*t^6 + f x.c7*t^7

theorem eval_add (x y : Coords) : eval t (add x y) = eval t x + eval t y := by
  simp only [eval, add, map_add]
  ring

theorem eval_scale (a : ZMod 25) (x : Coords) :
    eval t (scale a x) = algebraMap (ZMod 25) R a * eval t x := by
  simp only [eval, scale, map_mul]
  ring

variable (ht : traceRelation t = 0)
include ht

theorem eval_shift (x : Coords) : eval t (shift x) = t * eval t x := by
  simp only [eval, shift, map_neg, map_sub, map_add, map_mul, map_ofNat]
  unfold traceRelation at ht
  linear_combination -algebraMap (ZMod 25) R x.c7 * ht

theorem eval_mul (x y : Coords) : eval t (mul x y) = eval t x * eval t y := by
  simp only [mul, eval_add, eval_shift t ht, eval_scale]
  simp only [eval]
  ring

theorem eval_power (x : Coords) (bits : List Bool) :
    eval t (power x bits) = eval t x ^ exponent bits := by
  induction bits with
  | nil => simp [power, exponent, one, eval]
  | cons bit rest ih =>
    cases bit <;> simp [power, exponent, eval_mul t ht, ih, pow_add, two_mul]
end

def units (j : Fin 7) : Coords :=
  ([⟨1,4,-6,-10,5,6,-1,-1⟩,
    ⟨1,1,0,0,0,0,0,0⟩,
    ⟨1,-3,-6,4,5,-1,-1,0⟩,
    ⟨-1,1,1,0,0,0,0,0⟩,
    ⟨-1,-3,3,4,-1,-1,0,0⟩,
    ⟨-1,-2,1,1,0,0,0,0⟩,
    ⟨-1,2,3,-1,-1,0,0,0⟩] : List Coords).get j

def column (j : Fin 7) : Coords :=
  let a (i : Fin 8) := ((characters i j).val : ZMod 25)
  ⟨a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7⟩

private def bits := [false, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, true, false, true]

private theorem exponent_bits : exponent bits = 5^8-1 := by decide

private theorem power_columns : ∀ j : Fin 7,
    power (units j) bits = add one (scale 5 (column j)) := by
  decide +kernel

theorem eval_unit {R : Type*} [CommRing R] [Algebra (ZMod 25) R] (t : R) (j : Fin 7) :
    eval t (units j) = circular t j := by
  fin_cases j <;> simp [eval, units, circular, map_ofNat] <;> ring

/-- Checks every mod-25 character column in any realization of the trace relation. -/
theorem character_columns {R : Type*} [CommRing R] [Algebra (ZMod 25) R]
    (t : R) (ht : traceRelation t = 0) (j : Fin 7) :
    circular t j ^ (5^8-1) = 1 + 5 * eval t (column j) := by
  have h := congrArg (eval t) (power_columns j)
  rw [eval_power t ht, exponent_bits, eval_unit, eval_add, eval_scale, map_ofNat] at h
  simpa only [show eval t one = 1 by simp [eval, one]] using h

end Mod25

private def eliminate : Matrix (Fin 7) (Fin 8) (ZMod 5) :=
  !![2,1,0,2,1,0,4,0; 0,4,0,0,2,0,3,0; 1,2,3,0,2,0,1,0;
     0,2,3,0,3,0,2,0; 3,2,2,3,4,0,0,0; 4,4,1,3,3,0,2,0; 0,0,0,0,0,0,0,0]

private def lastColumn : Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  fun i j => if j = 6 then kernelExponent i else 0

private theorem elimination_entries : ∀ i j : Fin 7, (eliminate * characters) i j =
    (1 - lastColumn) i j := by
  change ∀ i j : Fin 7, (∑ k, eliminate i k * characters k j : ZMod 5) =
    (if i = j then 1 else 0) - lastColumn i j
  decide +kernel

/-- Exact kernel, including all five multiples of the displayed vector. -/
theorem character_kernel (e : Fin 7 → ZMod 5) :
    characters *ᵥ e = 0 ↔ ∀ i, e i = kernelExponent i * e 6 := by
  constructor
  · intro h i
    have hh : eliminate *ᵥ (characters *ᵥ e) = 0 := by rw [h, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, show eliminate * characters = 1 - lastColumn from
      funext (fun r => funext (elimination_entries r)), Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hh
    have := congrFun hh i
    simpa [Matrix.mulVec, dotProduct, lastColumn] using this
  · intro h
    have hk : ∀ i, (characters *ᵥ (fun j => (kernelExponent j : ZMod 5))) i = 0 := by
      decide +kernel
    ext i
    calc
      (characters *ᵥ e) i =
          (∑ j, characters i j * (kernelExponent j : ZMod 5)) * e 6 := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun j _ => by rw [h j, mul_assoc])
      _ = 0 := by change (characters *ᵥ (fun j => (kernelExponent j : ZMod 5))) i * e 6 = 0
                  rw [hk, zero_mul]

def unitValue (j : Fin 8) : F := ([70,89,4,43,67,53,8,30] : List F).get j

theorem kernel_specializes : ∀ j : Fin 8,
    ∏ i : Fin 7, circular (trace j) i ^ kernelExponent i = unitValue j := by
  decide +kernel

def factor (a b : F) (j : Fin 8) : F := a^2 + trace j*a*b + b^2

private theorem affine_nonzero : ∀ r : F, ∀ j : Fin 8, factor r 1 j ≠ 0 := by
  decide +kernel

private theorem projective_test : ∀ r : F, ∀ d : Fin 5,
    (∀ j : Fin 8, factor r 1 j ^ 20 * (unitValue 0 ^ d.val)^20 =
      factor r 1 0 ^ 20 * (unitValue j ^ d.val)^20) → r = 0 ∧ d = 0 := by
  decide +kernel

private theorem of_right_ne_zero (a b : F) (hb : b ≠ 0) (d : Fin 5)
    (h : ∀ j : Fin 8, ∃ w : F, factor a b j = unitValue j ^ d.val * w^5) :
    d = 0 ∧ a = 0 := by
  have scale (j : Fin 8) : factor (a/b) 1 j * b^2 = factor a b j := by
    unfold factor
    field_simp
  have power (j : Fin 8) : (factor (a/b) 1 j)^20 * (b^2)^20 = (unitValue j ^ d.val)^20 := by
    obtain ⟨w,hw⟩ := h j
    have hn := mul_ne_zero (affine_nonzero (a/b) j) (pow_ne_zero 2 hb)
    rw [scale, hw] at hn
    have h100 : w^(5*20) = 1 :=
      ZMod.pow_card_sub_one_eq_one (p := 101) (fun hz => by simp [hz] at hn)
    rw [← mul_pow, scale, hw, mul_pow, ← pow_mul w, h100, mul_one]
  have test (j : Fin 8) := calc
    (factor (a/b) 1 j)^20 * (unitValue 0 ^ d.val)^20
        = (factor (a/b) 1 j)^20 * ((factor (a/b) 1 0)^20 * (b^2)^20) := by rw [power]
    _ = (factor (a/b) 1 0)^20 * ((factor (a/b) 1 j)^20 * (b^2)^20) := by ring
    _ = (factor (a/b) 1 0)^20 * (unitValue j ^ d.val)^20 := by rw [power]
  obtain ⟨hr, hd⟩ := projective_test (a/b) d test
  exact ⟨hd, (div_eq_zero_iff.mp hr).resolve_right hb⟩

/-- Both axes are allowed. The excluded origin is the only nonprimitive residue pair.
The twist and the product of the bases must both vanish, in their respective rings. -/
theorem auxiliary_sieve (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) (d : Fin 5)
    (h : ∀ j : Fin 8, ∃ w : F, factor a b j = unitValue j ^ d.val * w^5) :
    d = 0 ∧ a*b = 0 := by
  rcases hab with ha | hb
  · have hs (j : Fin 8) : factor b a j = factor a b j := by unfold factor; ring
    obtain ⟨hd, hz⟩ := of_right_ne_zero b a ha d (fun j => (hs j).symm ▸ h j)
    exact ⟨hd, by simp [hz]⟩
  · obtain ⟨hd, hz⟩ := of_right_ne_zero a b hb d h
    exact ⟨hd, by simp [hz]⟩

/-- Reduction of the exponent word modulo five only changes it by a fifth power. -/
private theorem word_twist : ∀ d : ZMod 5, ∀ j : Fin 8, ∃ v : F,
    (∏ i : Fin 7, circular (trace j) i ^ (((kernelExponent i : ZMod 5)*d).val)) =
      unitValue j ^ d.val * v^5 := by
  decide +kernel

/-- Joint finite sieve: any circular-unit word whose tangent vanishes at 5
and whose eight specializations satisfy the descent equations at 101 is
trivial modulo fifth powers, and one base is divisible by 101. -/
theorem joint_sieve (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) (e : Fin 7 → ZMod 5)
    (h25 : characters *ᵥ e = 0)
    (h101 : ∀ j : Fin 8, ∃ w : F, factor a b j =
      (∏ i : Fin 7, circular (trace j) i ^ (e i).val) * w^5) :
    e = 0 ∧ a*b = 0 := by
  have he := (character_kernel e).mp h25
  have h (j : Fin 8) : ∃ w : F, factor a b j = unitValue j ^ (e 6).val * w^5 := by
    obtain ⟨y, hy⟩ := h101 j
    obtain ⟨v, hv⟩ := word_twist (e 6) j
    refine ⟨v*y, ?_⟩
    rw [hy, show (∏ i : Fin 7, circular (trace j) i ^ (e i).val) = _ from
      Finset.prod_congr rfl (fun i _ => congrArg (fun z : ZMod 5 => circular (trace j) i ^ z.val) (he i)), hv]
    ring
  obtain ⟨hd, hp⟩ := auxiliary_sieve a b hab (e 6) h
  exact ⟨funext (fun i => by simpa [show e 6 = 0 from hd] using he i), hp⟩

end Proofs.Beal.SeventeenUnitSieve
