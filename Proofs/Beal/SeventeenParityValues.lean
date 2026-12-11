module

public import Proofs.Beal.SeventeenAbelLog
public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-! # The even and odd primitive L-values in the conductor-85 residue -/

@[expose] public section
namespace Proofs.Beal.SeventeenParityValues

open Complex ZMod
open scoped Real ComplexConjugate
noncomputable section

variable {N : ℕ} [NeZero N]

private def lengthLog (j : ZMod N) : ℝ := Real.log ‖1-stdAddChar j‖
private def angle (j : ZMod N) : ℝ := (1-stdAddChar j).arg

private theorem neg_root (j : ZMod N) : stdAddChar (-j) = conj (stdAddChar j) := by
  exact stdAddChar.map_neg_eq_conj j

private theorem length_even (j : ZMod N) : lengthLog (-j) = lengthLog j := by
  have h : 1-stdAddChar (-j) = conj (1-stdAddChar j) := by rw [map_sub, map_one, neg_root]
  simp only [lengthLog, h, RCLike.norm_conj]

/-- The argument of the principal logarithm at a nonzero residue,
using its representative strictly between zero and the modulus. -/
theorem principal_argument (j : ZMod N) (hj : j ≠ 0) :
    (1-stdAddChar j).arg = Real.pi * (j.val / (N:ℝ) - 1/2) := by
  let t : ℝ := Real.pi * (j.val / (N:ℝ))
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ha : 0 < (j.val:ℝ) := by
    have hv : j.val ≠ 0 := by
      intro h
      apply hj
      exact (ZMod.natCast_zmod_val j).symm.trans (by rw [h, Nat.cast_zero])
    exact_mod_cast Nat.pos_of_ne_zero hv
  have hb : (j.val:ℝ) < N := by exact_mod_cast j.val_lt
  have ht : 0 < t := mul_pos Real.pi_pos (div_pos ha hn)
  have ht' : t < Real.pi := by
    simpa [t] using (mul_lt_mul_of_pos_left ((div_lt_one hn).mpr hb) Real.pi_pos)
  have root : stdAddChar j = exp (((2*t:ℝ):ℂ)*I) := by
    rw [stdAddChar_apply, toCircle_apply]
    dsimp [t]
    push_cast
    congr 1
    ring
  have polar : 1-stdAddChar j = ((2*Real.sin t:ℝ):ℂ) *
      (cos ((t-Real.pi/2:ℝ):ℂ) + sin ((t-Real.pi/2:ℝ):ℂ) * I) := by
    rw [root, exp_mul_I, ←ofReal_cos, ←ofReal_sin, ←ofReal_cos, ←ofReal_sin,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_two_mul, Real.cos_two_mul]
    push_cast
    have trig := congrArg (fun x : ℝ => (x:ℂ)) (Real.sin_sq_add_cos_sq t)
    push_cast at trig
    linear_combination -2*trig
  rw [polar, arg_mul_cos_add_sin_mul_I
    (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht ht'))
    (show t-Real.pi/2 ∈ Set.Ioc (-Real.pi) Real.pi from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)]
  dsimp [t]
  ring

private theorem angle_odd (j : ZMod N) : angle (-j) = -angle j := by
  by_cases h : j = 0
  · simp [h, angle]
  have : NeZero j := ⟨h⟩
  rw [angle, angle, principal_argument _ (neg_ne_zero.mpr h), principal_argument _ h,
    ZMod.val_neg_of_ne_zero, Nat.cast_sub j.val_lt.le]
  field_simp [NeZero.ne (N:ℝ)]
  ring

/-- The full logarithmic sum over residues, before imposing parity. -/
private theorem primitive_norm {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) (hχ : χ.IsPrimitive) :
    Real.sqrt N * ‖DirichletCharacter.LFunction χ⁻¹ 1‖ =
      ‖∑ j, χ j * log (1-stdAddChar j)‖ := by
  have eq := congrArg norm (SeventeenAbelLog.primitive_log_sum hN hχ)
  simp only [norm_mul, DirichletCharacter.norm_neg_one, one_mul, χ.norm_gaussSum_stdAddChar hχ] at eq
  rw [eq]
  let f (j : ZMod N) := χ j * (-log (1-stdAddChar (-j)))
  have swap := Equiv.sum_comp (Equiv.neg (ZMod N)) f
  change ‖∑ j, f j‖ = _
  rw [←swap]
  have terms (j : ZMod N) : f ((Equiv.neg (ZMod N)) j) =
      -χ (-1) * (χ j * log (1-stdAddChar j)) := by
    simp only [f, Equiv.neg_apply, neg_neg]
    rw [←neg_one_mul j, map_mul]
    ring
  simp_rw [terms]
  rw [←Finset.mul_sum, norm_mul, norm_neg, DirichletCharacter.norm_neg_one, one_mul]

private theorem split_log (χ : DirichletCharacter ℂ N) :
    ∑ j, χ j * log (1-stdAddChar j) =
      (∑ j, χ j * (lengthLog j : ℂ)) + (∑ j, χ j * (angle j : ℂ)) * I := by
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ←mul_add]
  apply congrArg (fun z : ℂ => χ j*z)
  simpa only [log_re, log_im, lengthLog, angle] using (re_add_im (log (1-stdAddChar j))).symm

/-- Absolute primitive logarithmic sum for a character with χ(-1) = 1. -/
theorem even_norm {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) (hχ : χ.IsPrimitive)
    (he : χ.Even) : Real.sqrt N * ‖DirichletCharacter.LFunction χ⁻¹ 1‖ =
      ‖∑ j, χ j * (Real.log ‖1-stdAddChar j‖ : ℂ)‖ := by
  rw [primitive_norm hN hχ, split_log]
  have opposite : Function.Odd (fun j => χ j * (angle j : ℂ)) := by
    intro j
    simp only [he.to_fun j, angle_odd, ofReal_neg, mul_neg]
  rw [opposite.sum_eq_zero, zero_mul, add_zero]
  rfl

/-- The first generalized Bernoulli number for a nontrivial primitive character. -/
def firstBernoulli (χ : DirichletCharacter ℂ N) : ℂ :=
  (∑ j, (j.val : ℂ) * χ j) / (N:ℂ)

/-- Absolute primitive first-Bernoulli formula for a character with χ(-1) = -1. -/
theorem odd_norm {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) (hχ : χ.IsPrimitive)
    (ho : χ.Odd) : Real.sqrt N * ‖DirichletCharacter.LFunction χ⁻¹ 1‖ =
      Real.pi * ‖firstBernoulli χ‖ := by
  have cancel : Function.Odd (fun j => χ j * (lengthLog j : ℂ)) := by
    intro j
    simp only [ho.to_fun j, length_even, neg_mul]
  have mean := ho.to_fun.sum_eq_zero
  have terms (j : ZMod N) : χ j * (angle j : ℂ) =
      (Real.pi:ℂ) * ((j.val : ℂ)*χ j) / N - ((Real.pi:ℂ)/2)*χ j := by
    by_cases hj : j = 0
    · simp [hj, χ.map_zero' hN]
    · rw [angle, principal_argument j hj]
      push_cast
      ring
  rw [primitive_norm hN hχ, split_log, cancel.sum_eq_zero, zero_add, norm_mul, norm_I, mul_one]
  simp_rw [terms]
  rw [Finset.sum_sub_distrib, ←Finset.sum_div, ←Finset.mul_sum, ←Finset.mul_sum,
    mean, mul_zero, sub_zero, mul_div_assoc, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rfl

end
end Proofs.Beal.SeventeenParityValues
