module

public import Proofs.Beal.SeventeenIdealPrimePowers
public import Proofs.Beal.SeventeenCharacterEulerFactors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! # Factorization of the conductor-85 Dedekind zeta function -/

@[expose] public section
namespace Proofs.Beal.SeventeenZetaFactorization

open NumberField Finset SeventeenConductorSupport SeventeenIdealEulerFactors
open SeventeenIdealPrimePowers SeventeenCharacterEulerFactors DirichletCharacter
open scoped Classical PowerSeries
noncomputable section

abbrev Character := DirichletCharacter ℂ 85

private local instance (χ : Character) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

private def primeSeries (p : ℕ) (f : ArithmeticFunction ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => f (p^k))

private theorem primeSeries_mul {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℂ) :
    primeSeries p (f*g) = primeSeries p f * primeSeries p g := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [primeSeries, PowerSeries.coeff_mk, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => f i * g j), Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by simpa only [mem_range, Nat.lt_succ_iff] using hi) hp.pos]

private theorem primeSeries_one {p : ℕ} (hp : p.Prime) :
    primeSeries p 1 = 1 := by
  ext k
  cases k with
  | zero => simp [primeSeries, PowerSeries.coeff_one]
  | succ k => simp [primeSeries, ArithmeticFunction.one_apply,
      PowerSeries.coeff_one, hp.ne_one]

private def arith (χ : Character) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => χ.primitiveCharacter n)

private def convolution : ArithmeticFunction ℂ := ∏ χ : Character, arith χ

private theorem convolution_multiplicative : convolution.IsMultiplicative := by
  suffices ∀ s : Finset Character, (∏ χ ∈ s, arith χ).IsMultiplicative from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (isMultiplicative_toArithmeticFunction a.primitiveCharacter).mul ih

private theorem primeSeries_arith {p : ℕ} (hp : p.Prime) (χ : Character) :
    primeSeries p (arith χ) = PowerSeries.rescale (χ.primitiveCharacter p) (PowerSeries.mk 1) := by
  ext k
  rw [primeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp [arith, toArithmeticFunction, hp.ne_zero]

private theorem product_inverse {p : ℕ} (hp : p.Prime) (s : Finset Character) :
    primeSeries p (∏ χ ∈ s, arith χ) *
      (∏ χ ∈ s, (1 - PowerSeries.C (χ.primitiveCharacter p) * PowerSeries.X)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [primeSeries_one hp]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, primeSeries_mul hp, mul_mul_mul_comm, ih, mul_one,
      primeSeries_arith hp]
    have geom := congrArg (PowerSeries.rescale (a.primitiveCharacter p))
      (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
    simpa only [map_mul,map_sub,map_one,PowerSeries.rescale_X] using geom

private theorem denominator_series (p : ℕ) [Fact p.Prime] :
    (∏ χ : Character, (1-PowerSeries.C (χ.primitiveCharacter p)*PowerSeries.X)) =
      (1-PowerSeries.X^(degree p) : PowerSeries ℂ)^(64/(ramification p * degree p)) := by
  have poly : (∏ χ : Character, (1-Polynomial.C (χ.primitiveCharacter p)*Polynomial.X)) =
      (1-Polynomial.X^(degree p) : Polynomial ℂ)^(64/(ramification p * degree p)) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_prod]
    simpa using primitive_polynomial p x
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℂ)) poly
  simpa only [map_prod,map_sub,map_mul,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] using h

private theorem local_counts (p k : ℕ) (hp : p.Prime) :
    convolution (p^k) = (localCoefficient p k : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := degree p
  let g := 64/(ramification p * degree p)
  have gpos : 0 < g := by
    rw [show g = (primesAbove p).ncard from (prime_count p).symm]
    exact Set.ncard_pos (Algebra.QuasiFinite.finite_primesOver _)
      |>.mpr (Set.nonempty_coe_sort.mp (Ideal.nonempty_primesOver (S:=O) _))
  have fn : f ≠ 0 := by
    intro zero
    have : degree p = 0 := zero
    simp [g, this] at gpos
  let expand := PowerSeries.expand (R:=ℂ) f fn
  let B := expand (PowerSeries.invOneSubPow ℂ g).val
  let D : PowerSeries ℂ := (1-PowerSeries.X^f)^g
  have inverse : primeSeries p convolution * D = 1 := by
    simpa only [convolution, denominator_series, D, f, g] using product_inverse hp univ
  have binomial : D*B = 1 := by
    have h := congrArg expand (PowerSeries.invOneSubPow ℂ g).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
    simpa only [map_mul,map_pow,map_sub,map_one,expand,PowerSeries.expand_X,B,D] using h
  have same : primeSeries p convolution = B := by
    calc
      _ = primeSeries p convolution * (D*B) := by rw [binomial,mul_one]
      _ = B := by rw [←mul_assoc,inverse,one_mul]
  have coeff := congrArg (PowerSeries.coeff k) same
  rw [show PowerSeries.coeff k (primeSeries p convolution) = convolution (p^k) from
    PowerSeries.coeff_mk ..] at coeff
  rw [coeff]
  simp only [B, expand, PowerSeries.coeff_expand,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ g gpos, PowerSeries.coeff_mk,
    localCoefficient]
  change (if f ∣ k then (((g-1+k/f).choose (g-1) : ℕ) : ℂ) else 0) =
    ((if f ∣ k then (g+k/f-1).choose (k/f) else 0 : ℕ):ℂ)
  split_ifs <;> norm_num
  have adjust (a b : ℕ) (ha : 0<a) : a-1+b = a+b-1 := by omega
  rw [Nat.choose_symm_add, adjust g _ gpos]

private theorem character_hasSum (χ : Character) {s : ℂ} (hs : 1<s.re) :
    LSeriesHasSum (arith χ) s (LFunction χ.primitiveCharacter s) := by
  have eq {n : ℕ} (hn : n ≠ 0) : χ.primitiveCharacter n = arith χ n :=
    χ.primitiveCharacter.apply_eq_toArithmeticFunction_apply hn
  have summable := (LSeriesSummable_congr s eq).mp
    (χ.primitiveCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [LFunction_eq_LSeries _ hs, LSeries_congr eq s]
  exact summable.LSeriesHasSum

/-- The actual ideal-counting Dedekind series factors into the 64
primitive Dirichlet L-functions on the half-plane of absolute convergence. -/
theorem zeta_factorization {s : ℂ} (hs : 1<s.re) :
    dedekindZeta E s = ∏ χ : Character,
      @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  rw [zeta_eq_of_local_counts convolution convolution_multiplicative local_counts]
  suffices ∀ t : Finset Character, LSeriesHasSum (∏ χ ∈ t, arith χ : ArithmeticFunction ℂ) s
      (∏ χ ∈ t, LFunction χ.primitiveCharacter s) from (this univ).LSeries_eq
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty, ArithmeticFunction.one_eq_delta]
    change HasSum (LSeries.term LSeries.delta s) 1
    exact (hasSum_ite_eq (1:ℕ) (1:ℂ)).congr_fun (LSeries.term_delta s)
  | insert a t ht ih =>
    simp only [prod_insert ht]
    exact ArithmeticFunction.LSeriesHasSum_mul (character_hasSum a hs) ih

end
end Proofs.Beal.SeventeenZetaFactorization
