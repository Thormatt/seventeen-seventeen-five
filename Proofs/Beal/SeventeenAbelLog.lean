module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The logarithm value at one for an additive character -/

@[expose] public section
namespace Proofs.Beal.SeventeenAbelLog

open Complex Filter Set
open scoped Topology
noncomputable section

private def weight (s : ℝ) (n : ℕ) : ℝ := (n + 1 : ℝ) ^ (-s)

private theorem difference_bound {s : ℝ} (hs : s ∈ Icc 1 2) (n : ℕ) :
    |weight s (n+1) - weight s n| ≤ 2 * (((n:ℝ)+1)^2)⁻¹ := by
  let x : ℝ := n + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have xp : 0 < x := by linarith
  have bp : 0 < x+1 := by linarith
  have ratio : 0 < x/(x+1) := div_pos xp bp
  have ratio1 : x/(x+1) ≤ 1 := (div_le_one bp).mpr (by linarith)
  have hsquare : (x/(x+1))^2 ≤ (x/(x+1))^s := by
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_ge ratio ratio1 hs.2 : (x/(x+1))^(2:ℝ) ≤ _)
  have factor : (x+1)^(-s) = x^(-s)*(x/(x+1))^s := by
    rw [Real.div_rpow xp.le bp.le, Real.rpow_neg xp.le, Real.rpow_neg bp.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos xp s), ne_of_gt (Real.rpow_pos_of_pos bp s)]
  have invbound : x^(-s) ≤ x⁻¹ := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hs.1)
  change |(↑(n+1)+1:ℝ)^(-s) - x^(-s)| ≤ 2*(x^2)⁻¹
  rw [Nat.cast_add_one, show (n:ℝ)+1+1 = x+1 by rfl, abs_of_nonpos
    (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos xp (by linarith) (by linarith [hs.1])))]
  calc
    -((x + 1)^(-s) - x^(-s)) = x^(-s)*(1-(x/(x+1))^s) := by rw [factor]; ring
    _ ≤ x^(-s)*(1-(x/(x+1))^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ x⁻¹*(1-(x/(x+1))^2) := mul_le_mul_of_nonneg_right invbound
      (by nlinarith [mul_nonneg ratio.le (sub_nonneg.mpr ratio1)])
    _ ≤ 2*(x^2)⁻¹ := by
      field_simp
      nlinarith [sq_nonneg x]

private def domain : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ Icc 1 2}

private def differenceSeries (w : ℂ) (s : ℝ) : ℂ :=
  w + ∑' n : ℕ, w^(n+2) * ((weight s (n+1) - weight s n : ℝ) : ℂ)

private theorem continuous_series : ContinuousOn (fun p : ℂ×ℝ => differenceSeries p.1 p.2) domain := by
  apply continuous_fst.continuousOn.add
  apply continuousOn_tsum (u := fun n : ℕ => 2 * (((n:ℝ)+1)^2)⁻¹)
  · intro n
    apply Continuous.continuousOn
    unfold weight
    fun_prop (disch := positivity)
  · have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_add_one] using h.mul_left 2
  · intro n p hp
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hp.1)).trans
      (difference_bound hp.2 n)

private theorem multiply_series (w : ℂ) (s : ℝ)
    (h : Summable (fun n : ℕ => w^(n+1) * (weight s n : ℂ))) :
    (1-w) * (∑' n : ℕ, w^(n+1) * (weight s n : ℂ)) = differenceSeries w s := by
  let f (n : ℕ) := w^(n+1) * (weight s n : ℂ)
  have tail : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr h
  have first : f 0 = w := by simp [f, weight]
  have terms (n : ℕ) : w^(n+2) * ((weight s (n+1) - weight s n : ℝ) : ℂ) =
      f (n+1) - w * f n := by
    simp only [Complex.ofReal_sub, f, pow_succ]
    ring
  change (1-w)*(∑' n, f n) = _
  rw [differenceSeries, tsum_congr terms, tail.tsum_sub (h.mul_left w), tsum_mul_left]
  have shift := (show Summable f from h).tsum_eq_zero_add
  rw [first] at shift
  linear_combination shift

private theorem series_in_disk {w : ℂ} (hw : ‖w‖ < 1) :
    differenceSeries w 1 = (1-w) * (-log (1-w)) := by
  have expansion := Complex.hasSum_taylorSeries_neg_log' hw
  have term (n : ℕ) : w^(n+1) / (n+1:ℂ) = w^(n+1) * (weight 1 n : ℂ) := by
    simp [weight, Real.rpow_neg_one, div_eq_mul_inv]
  have h := expansion.congr_fun (fun n => (term n).symm)
  rw [←multiply_series w 1 h.summable, h.tsum_eq]

private theorem series_on_circle {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    differenceSeries z 1 = (1-z) * (-log (1-z)) := by
  have slit : 1-z ∈ slitPlane := by
    by_cases hi : z.im = 0
    · apply Or.inl
      have hr := z.re_le_norm
      have hrne : z.re ≠ 1 := fun eq => hne (Complex.ext (by simpa using eq) (by simpa using hi))
      simp only [sub_re, one_re]
      linarith [lt_of_le_of_ne (by simpa [hz] using hr : z.re ≤ 1) hrne]
    · exact Or.inr (by simpa using hi)
  let rad (r : ℝ) := (r:ℂ)*z
  have radial : Tendsto rad (𝓝[<] (1:ℝ)) (𝓝 z) := by
    simpa [rad] using ((Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)).mul_const z
  have inside : ∀ᶠ r in 𝓝[<] (1:ℝ), ‖rad r‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr
    simpa [rad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hz] using hr.2
  have path : Tendsto (fun r => (rad r, (1:ℝ))) (𝓝[<] (1:ℝ)) (𝓝[domain] (z,1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radial.prodMk_nhds tendsto_const_nhds,
      inside.mono fun _ hr => ⟨hr.le, by constructor <;> norm_num⟩⟩
  have p := (continuous_series (x := (z,1)) ⟨hz.le, by constructor <;> norm_num⟩).tendsto.comp path
  have oneSub : Tendsto (fun r => 1-rad r) (𝓝[<] (1:ℝ)) (𝓝 (1-z)) := tendsto_const_nhds.sub radial
  exact tendsto_nhds_unique (p.congr' (inside.mono fun _ hr => series_in_disk hr))
    (oneSub.mul (oneSub.clog slit).neg)

private theorem char_power {N : ℕ} (ψ : AddChar (ZMod N) ℂ) (n : ℕ) :
    ψ (n : ZMod N) = ψ 1 ^ n := by
  simpa only [nsmul_eq_mul, mul_one] using ψ.map_nsmul_eq_pow n 1

private theorem series_at_exponent {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ)
    {s : ℝ} (hs : 1 < s) :
    differenceSeries (ψ 1) s = (1-ψ 1) * ZMod.LFunction ψ (s:ℂ) := by
  let f := fun n : ℕ => LSeries.term (fun m : ℕ => ψ (m : ZMod N)) (s:ℂ) n
  have allTerms : Summable f := ZMod.LSeriesSummable_of_one_lt_re ψ hs
  have shifted : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr allTerms
  have eq (n : ℕ) : f (n+1) = (ψ 1)^(n+1) * (weight s n : ℂ) := by
    unfold f weight
    rw [LSeries.term_of_ne_zero (by omega), char_power, Real.rpow_neg (by positivity),
      Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have sum : (∑' n : ℕ, (ψ 1)^(n+1) * (weight s n : ℂ)) = ZMod.LFunction ψ (s:ℂ) := by
    rw [ZMod.LFunction_eq_LSeries ψ hs, ←tsum_congr eq]
    simpa only [f, LSeries.term_zero, zero_add, LSeries] using allTerms.tsum_eq_zero_add.symm
  rw [←multiply_series _ _ (shifted.congr eq), sum]

/-- The periodic L-function of every nontrivial additive character of a finite
cyclic group takes the negative principal logarithm at one. -/
theorem LFunction_one {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hne : ψ ≠ 0) :
    ZMod.LFunction ψ 1 = -log (1-ψ 1) := by
  let z := ψ 1
  have hz : ‖z‖ = 1 := ψ.norm_apply _
  have zne : z ≠ 1 := by
    intro h
    apply hne
    ext a
    rw [←ZMod.natCast_zmod_val a, char_power, show ψ 1 = 1 from h, one_pow]
    rfl
  have path : Tendsto (fun s : ℝ => (z,s)) (𝓝[>] (1:ℝ)) (𝓝[domain] (z,1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1:ℝ) < 2)] with s hs
    exact ⟨hz.le, hs.1.le, hs.2.le⟩
  have atOne := (continuous_series (x := (z,1)) ⟨hz.le, by constructor <;> norm_num⟩).tendsto.comp path
  have continuousL := (ZMod.differentiableAt_LFunction ψ 1
    (Or.inr (AddChar.sum_eq_zero_iff_ne_zero.mpr hne))).continuousAt
  have limit : Tendsto (fun s : ℝ => ZMod.LFunction ψ (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (ZMod.LFunction ψ 1)) :=
    continuousL.tendsto.comp (by simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds)
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have result : differenceSeries z 1 = (1-z)*ZMod.LFunction ψ 1 := tendsto_nhds_unique (atOne.congr'
    (above.mono fun s hs => series_at_exponent ψ hs))
    (tendsto_const_nhds.mul limit)
  change differenceSeries z 1 = (1-z)*ZMod.LFunction ψ 1 at result
  rw [series_on_circle hz zne] at result
  exact mul_left_cancel₀ (sub_ne_zero.mpr zne.symm) result.symm

open HurwitzZeta ZMod

/-- Rational exponential zeta values, with the convention of Mathlib's
standard additive character. -/
theorem expZeta_one {N : ℕ} [NeZero N] {j : ZMod N} (hj : j ≠ 0) :
    expZeta (toAddCircle j) 1 = -log (1-stdAddChar j) := by
  rw [←LFunction_stdAddChar_eq_expZeta j 1 (.inl hj)]
  have character : (fun k => stdAddChar (j*k)) = ⇑(stdAddChar.mulShift j) := by
    funext k
    rw [AddChar.mulShift_apply]
  rw [character]
  simpa only [AddChar.mulShift_apply, mul_one] using
    LFunction_one (stdAddChar.mulShift j) (isPrimitive_stdAddChar N hj)

/-- The Fourier transform convention contributes a minus sign on the
argument of the standard additive character. -/
theorem fourier_log_sum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (h : f 0 = 0) :
    ZMod.LFunction (ZMod.dft f) 1 = ∑ j, f j * (-log (1-stdAddChar (-j))) := by
  rw [LFunction_dft f (.inl h)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj, h]
  · rw [expZeta_one (neg_ne_zero.mpr hj)]

/-- The finite logarithmic expression for an inverse primitive Dirichlet
character at one, with its Gauss sum kept on the left. -/
theorem primitive_log_sum {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    (χ⁻¹ (-1) * gaussSum χ stdAddChar) * DirichletCharacter.LFunction χ⁻¹ 1 =
      ∑ j, χ j * (-log (1-stdAddChar (-j))) := by
  rw [←fourier_log_sum χ (χ.map_zero' hN)]
  let c := χ⁻¹ (-1) * gaussSum χ stdAddChar
  have transform : ZMod.dft (χ : ZMod N → ℂ) = fun j => c * χ⁻¹ j := by
    funext j
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, ←neg_one_mul j, map_mul]
    dsimp [c]
    ring
  rw [transform, DirichletCharacter.LFunction, ZMod.LFunction, ZMod.LFunction]
  simp only [mul_assoc, ←Finset.mul_sum]
  ring

end
end Proofs.Beal.SeventeenAbelLog
