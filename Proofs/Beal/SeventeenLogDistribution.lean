module

public import Proofs.Beal.SeventeenParityValues
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! # Distribution of cyclotomic logarithms on raising the conductor -/

@[expose] public section
namespace Proofs.Beal.SeventeenLogDistribution

open Finset Complex ZMod DirichletCharacter Polynomial
open scoped Classical
noncomputable section

/-- The logarithmic character sum on all residues of the specified level. -/
def logSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ j, χ j * (Real.log ‖1 - stdAddChar j‖ : ℂ)

private def phase (N n : ℕ) [NeZero N] : ℂ := stdAddChar (n : ZMod N)
private def weight (N n : ℕ) [NeZero N] : ℂ := Real.log ‖1 - phase N n‖

private theorem sum_blocks (d l : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range (d*l), f n = ∑ k ∈ range l, ∑ a ∈ range d, f (d*k+a) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

private theorem as_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    logSum χ = ∑ a ∈ range N, χ (a : ZMod N) * weight N a := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [logSum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp only [weight, phase]
    let F (x : ZMod (N+1)) := χ x * (Real.log ‖1 - stdAddChar x‖ : ℂ)
    exact congrArg F (natCast_zmod_val j).symm

private theorem phase_exp (N n : ℕ) [NeZero N] :
    phase N n = exp (2 * Real.pi * I * n / N) := by
  simpa only [phase, Int.cast_natCast] using (stdAddChar_coe (N:=N) (n:ℤ))

private theorem phase_scale (d l n : ℕ) [NeZero d] [NeZero l] :
    phase (d*l) (l*n) = phase d n := by
  rw [phase_exp,phase_exp]
  congr 1
  push_cast
  field_simp [show (l:ℂ) ≠ 0 by exact_mod_cast NeZero.ne l,
    show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]

private theorem phase_pow (d l n : ℕ) [NeZero d] [NeZero l] :
    phase (d*l) n ^ l = phase d n := by
  rw [←phase_scale d l n]
  change stdAddChar (n : ZMod (d*l)) ^ l = stdAddChar ((l*n : ℕ) : ZMod (d*l))
  rw [←AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]

private theorem phase_block (d l a k : ℕ) [NeZero d] [NeZero l] :
    phase (d*l) (d*k+a) = phase l 1 ^ k * phase (d*l) a := by
  have base : phase (d*l) d = phase l 1 := by
    simpa [Nat.mul_comm] using phase_scale l d 1
  change stdAddChar ((d*k+a : ℕ) : ZMod (d*l)) = _
  rw [Nat.cast_add, AddChar.map_add_eq_mul]
  congr 1
  rw [←base]
  change stdAddChar ((d*k : ℕ) : ZMod (d*l)) = stdAddChar (d : ZMod (d*l))^k
  rw [←AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_comm (d : ZMod (d*l))]

private theorem all_roots (l : ℕ) [NeZero l] (x : ℂ) :
    ∏ k ∈ range l, (1-phase l 1 ^ k * x) = 1-x^l := by
  let z := phase l 1
  have prim : IsPrimitiveRoot z l := by
    simpa only [z,phase_exp,Nat.cast_one,mul_one] using
      (Complex.isPrimitiveRoot_exp l (NeZero.ne l))
  have roots : (range l).image (fun k => z^k) = nthRootsFinset l (1:ℂ) := by
    ext u
    rw [mem_image, mem_nthRootsFinset (NeZero.pos l)]
    constructor
    · rintro ⟨k,_,rfl⟩
      rw [← pow_mul, Nat.mul_comm, pow_mul, prim.pow_eq_one, one_pow]
    · intro h
      obtain ⟨k,hk,eq⟩ := prim.eq_pow_of_pow_eq_one h
      exact ⟨k,mem_range.mpr hk,eq⟩
  have eq := prim.pow_sub_pow_eq_prod_sub_mul (x:=1) (y:=x) (NeZero.pos l)
  rw [←roots,prod_image (fun i hi j hj h => prim.pow_inj (mem_range.mp hi) (mem_range.mp hj) h),
    one_pow] at eq
  exact eq.symm

private theorem sum_weights (d l a : ℕ) [NeZero d] [NeZero l] (ha : a < d) (hn : a ≠ 0) :
    ∑ k ∈ range l, weight (d*l) (d*k+a) = weight d a := by
  have prod : (∏ k ∈ range l, (1-phase (d*l) (d*k+a))) = 1-phase d a := by
    simp_rw [phase_block]
    rw [all_roots,phase_pow]
  have small : 1-phase d a ≠ 0 := by
    intro h
    have e : (a : ZMod d) = 0 := injective_stdAddChar
      ((sub_eq_zero.mp h).symm.trans stdAddChar.map_zero_eq_one.symm)
    have dvd := (ZMod.natCast_eq_zero_iff a d).mp e
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) ha dvd
  have nz : ∀ k ∈ range l, ‖1-phase (d*l) (d*k+a)‖ ≠ 0 := by
    intro k hk
    exact norm_ne_zero_iff.mpr ((prod_ne_zero_iff.mp (prod ▸ small)) k hk)
  have logs := congrArg (fun z : ℂ => Real.log ‖z‖) prod
  simp only [norm_prod,Real.log_prod nz] at logs
  simpa only [weight,ofReal_sum] using congrArg Complex.ofReal logs

private theorem induced_value {d l : ℕ} [NeZero d] [NeZero l] (hl : l.Prime)
    (χ : DirichletCharacter ℂ d) (n : ℕ) :
    changeLevel (dvd_mul_right d l) χ (n : ZMod (d*l)) =
      χ (n : ZMod d) - (if l ∣ n then χ (n : ZMod d) else 0) := by
  by_cases hn : n.Coprime (d*l)
  · have free := (hl.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hn).2.symm)
    rw [ite_eq_right free,sub_zero]
    simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' (dvd_mul_right d l) hn.isCoprime
  rw [MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime ..).mp h))]
  by_cases bad : l ∣ n
  · simp [bad]
  have hd : ¬n.Coprime d := fun h => hn (Nat.coprime_mul_iff_right.mpr
    ⟨h,(hl.coprime_iff_not_dvd.mpr bad).symm⟩)
  simp [bad, χ.map_nonunit (fun h => hd ((ZMod.isUnit_iff_coprime ..).mp h))]

private theorem unrestricted {d l : ℕ} [NeZero d] [NeZero l] (hd : d ≠ 1)
    (χ : DirichletCharacter ℂ d) :
    ∑ n ∈ range (d*l), χ (n : ZMod d) * weight (d*l) n = logSum χ := by
  rw [sum_blocks, sum_comm, as_range]
  apply sum_congr rfl
  intro a ha
  have val (k : ℕ) : ((d*k+a : ℕ) : ZMod d) = (a : ZMod d) := by simp
  simp_rw [val]
  rw [←mul_sum]
  by_cases zero : a=0
  · subst a
    simp [χ.map_zero' hd]
  rw [sum_weights _ _ _ (mem_range.mp ha) zero]

private theorem multiples {d l : ℕ} [NeZero d] [NeZero l] (f : ℕ → ℂ) :
    ∑ n ∈ range (d*l), (if l ∣ n then f n else 0) = ∑ a ∈ range d, f (l*a) := by
  conv_lhs => rw [Nat.mul_comm d l, sum_blocks]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single 0]
  · simp
  · intro a ha hn
    have not_dvd : ¬l ∣ l*k+a := fun h => (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero hn) (mem_range.mp ha)) ((Nat.dvd_add_iff_right (dvd_mul_right l k)).mpr h)
    simp [not_dvd]
  · simp [NeZero.pos l]

/-- Removing the multiples of the new prime multiplies the logarithmic sum
by the Euler factor at zero. This identity holds for every character of level d. -/
theorem change_level {d l : ℕ} [NeZero d] [NeZero l] (hd : d ≠ 1) (hl : l.Prime)
    (χ : DirichletCharacter ℂ d) :
    logSum (changeLevel (dvd_mul_right d l) χ) = (1-χ (l : ZMod d)) * logSum χ := by
  rw [as_range]
  simp_rw [induced_value hl, sub_mul, ite_mul,zero_mul]
  rw [sum_sub_distrib, unrestricted hd, multiples]
  have scaled (a : ℕ) : χ ((l*a : ℕ) : ZMod d) * weight (d*l) (l*a) =
      χ (l : ZMod d) * (χ (a : ZMod d) * weight d a) := by
    rw [Nat.cast_mul,map_mul,mul_assoc]
    simp only [weight,phase_scale]
  simp_rw [scaled]
  rw [←mul_sum,←as_range]
  ring

theorem from_five (χ : DirichletCharacter ℂ 5) :
    logSum (changeLevel (by decide : 5 ∣ 85) χ) = (1 - χ (17 : ZMod 5)) * logSum χ :=
  change_level (l:=17) (by decide) (by decide) χ

theorem from_seventeen (χ : DirichletCharacter ℂ 17) :
    logSum (changeLevel (by decide : 17 ∣ 85) χ) = (1 - χ (5 : ZMod 17)) * logSum χ :=
  change_level (l:=5) (by decide) (by decide) χ

end
end Proofs.Beal.SeventeenLogDistribution
