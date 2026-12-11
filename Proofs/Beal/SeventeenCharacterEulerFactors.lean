module

public import Proofs.Beal.SeventeenIdealEulerFactors
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Local Euler factors from the actual complex Dirichlet characters -/

@[expose] public section
namespace Proofs.Beal.SeventeenCharacterEulerFactors

open Finset Complex DirichletCharacter
open Polynomial (nthRootsFinset mem_nthRootsFinset)
open SeventeenIdealEulerFactors
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

/-- Every root of the order of a unit occurs equally often on evaluating
all characters at that unit. Orthogonality computes the fibre directly. -/
theorem value_count {a : ZMod N} (ha : IsUnit a) {u : ℂ} (hu : u^(orderOf a)=1) :
    (univ.filter (fun χ : DirichletCharacter ℂ N => χ a=u)).card = N.totient / orderOf a := by
  let f := orderOf a
  have hf : 0<f := ha.isOfFinOrder.orderOf_pos
  have un : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hf.ne'] at hu
    exact zero_ne_one hu
  have geo (χ : DirichletCharacter ℂ N) :
      ∑ k ∈ range f, (χ a/u)^k = if χ a=u then (f:ℂ) else 0 := by
    by_cases eq : χ a=u
    · simp [eq, un]
    · rw [ite_eq_right eq, geom_sum_eq (by simpa [div_eq_one_iff_eq un] using eq),
        div_pow, ←map_pow, pow_orderOf_eq_one, map_one, hu]
      simp
  have trace : ∑ k ∈ range f, ∑ χ : DirichletCharacter ℂ N, (χ a/u)^k = (N.totient:ℂ) := by
    rw [sum_eq_single 0]
    · simp only [pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, ←Nat.card_eq_fintype_card,
        card_eq_totient_of_hasEnoughRootsOfUnity]
    · intro k hk hzero
      have ne : a^k ≠ 1 := by
        intro h
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hzero) (mem_range.mp hk))
          (orderOf_dvd_iff_pow_eq_one.mpr h)
      simp_rw [div_pow, ←map_pow]
      rw [←sum_div, sum_characters_eq_zero ℂ ne, zero_div]
    · simp [hf]
  rw [sum_comm] at trace
  simp_rw [geo] at trace
  have sumCard : (∑ χ : DirichletCharacter ℂ N, if χ a=u then (f:ℂ) else 0) =
      ((univ.filter (fun χ : DirichletCharacter ℂ N => χ a=u)).card:ℂ)*f := by
    rw [←Finset.sum_filter]
    simp
  rw [sumCard] at trace
  apply Nat.eq_div_of_mul_eq_right hf.ne'
  rw [mul_comm]
  exact_mod_cast trace

/-- The local denominator for all characters of a modulus, evaluated
at any complex T and any invertible residue a. -/
theorem all_character_factor {a : ZMod N} (ha : IsUnit a) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ N, (1-χ a*T)) =
      (1-T^(orderOf a))^(N.totient / orderOf a) := by
  let f := orderOf a
  have hf : 0<f := ha.isOfFinOrder.orderOf_pos
  let roots := nthRootsFinset f (1:ℂ)
  have covers (χ : DirichletCharacter ℂ N) (_ : χ ∈ univ) : χ a ∈ roots :=
    (mem_nthRootsFinset hf 1).mpr (by rw [←map_pow, pow_orderOf_eq_one, map_one])
  rw [←prod_fiberwise_of_maps_to' covers (fun u : ℂ => 1-u*T)]
  have size (u : ℂ) (hu : u ∈ roots) :
      (∏ _χ ∈ univ.filter (fun χ : DirichletCharacter ℂ N => χ a=u), (1-u*T)) =
        (1-u*T)^(N.totient/f) := by
    rw [prod_const, value_count ha ((mem_nthRootsFinset hf 1).mp hu)]
  rw [prod_congr rfl size, prod_pow]
  congr 1
  have prim := Complex.isPrimitiveRoot_exp f hf.ne'
  simpa only [one_pow] using (prim.pow_sub_pow_eq_prod_sub_mul (x:=1) (y:=T) hf).symm

omit [NeZero N] in
/-- Inducing a primitive character to level N preserves its values on
integers prime to N. -/
theorem primitive_value (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Coprime N) :
    χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod N) := by
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hp.isCoprime

/-- At a prime dividing a squarefree level pq exactly once, the surviving
primitive values come precisely from the characters lifted from q. -/
theorem remove_ramified_prime {p q : ℕ} [NeZero q] (level : N=p*q) (cop : p.Coprime q) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ N, (1-χ.primitiveCharacter (p : ZMod χ.conductor)*T)) =
      ∏ ψ : DirichletCharacter ℂ q, (1-ψ (p : ZMod q)*T) := by
  have dvd : q ∣ N := level ▸ dvd_mul_left q p
  let lift := DirichletCharacter.changeLevel (R:=ℂ) dvd
  symm
  apply Fintype.prod_of_injective lift (changeLevel_injective dvd)
  · intro χ outside
    suffices zero : χ.primitiveCharacter (p : ZMod χ.conductor) = 0 by simp [zero]
    by_contra nonzero
    have ok : IsUnit (p : ZMod χ.conductor) := MulChar.apply_ne_zero_iff.mp nonzero
    have small := ((ZMod.isUnit_iff_coprime ..).mp ok).symm
    have divides : χ.conductor ∣ q := small.dvd_mul_left.mp (level ▸ χ.conductor_dvd_level)
    obtain ⟨_,ψ,eq⟩ := (mem_conductorSet_iff_conductor_dvd χ dvd).mpr divides
    exact outside ⟨ψ,eq.symm⟩
  · intro ψ
    have eq := primitiveCharacter_changeLevel_apply dvd ψ (p:ℤ)
    simp only [Int.cast_natCast] at eq
    rw [eq, primitive_value ψ cop]

/-- The local identity in a free complex parameter. All characters have
level 85 on the index set and are evaluated at their primitive conductor. -/
theorem primitive_polynomial (p : ℕ) [hp : Fact p.Prime] (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ 85, (1-χ.primitiveCharacter (p : ZMod χ.conductor)*T)) =
      (1-T^(degree p)) ^ (64/(ramification p*degree p)) := by
  by_cases h5 : p=5
  · subst p
    have ord : orderOf ((5:ℕ):ZMod 17) = 16 :=
      orderOf_eq_prime_pow (p:=2) (n:=3) (by decide) (by decide)
    rw [remove_ramified_prime (q:=17) (by decide) (by decide),
      all_character_factor ((ZMod.isUnit_iff_coprime 5 17).mpr (by decide)), ord]
    norm_num [degree,ramification,show Nat.totient 17=16 by decide]
  by_cases h17 : p=17
  · subst p
    have ord : orderOf ((17:ℕ):ZMod 5) = 4 :=
      orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
    rw [remove_ramified_prime (q:=5) (by decide) (by decide),
      all_character_factor ((ZMod.isUnit_iff_coprime 17 5).mpr (by decide)), ord]
    norm_num [degree,ramification,show Nat.totient 5=4 by decide]
  have cop : p.Coprime 85 := hp.out.coprime_iff_not_dvd.mpr fun h => by
    rcases hp.out.dvd_mul.mp (show p ∣ 5*17 from h) with h|h
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    · exact h17 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
  simp_rw [primitive_value _ cop]
  rw [all_character_factor ((ZMod.isUnit_iff_coprime ..).mpr cop)]
  simp [degree,ramification,h5,h17,show Nat.totient 85=64 by decide]

/-- All primitive local Euler denominators, including the primes 5 and
17, agree with the product over actual prime ideals above p. -/
theorem primitive_factor (p : ℕ) [Fact p.Prime] (s : ℝ) :
    (∏ χ : DirichletCharacter ℂ 85, (1-χ.primitiveCharacter (p : ZMod χ.conductor) *
      (((p:ℝ)^(-s):ℝ):ℂ))) = (denominator p s:ℂ) := by
  rw [primitive_polynomial, denominator_eq]
  push_cast
  rfl

end
end Proofs.Beal.SeventeenCharacterEulerFactors
