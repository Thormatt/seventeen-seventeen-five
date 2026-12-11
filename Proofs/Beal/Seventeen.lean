module

public import Proofs.Beal.SeventeenPrimitiveResidue
public import Proofs.Beal.SeventeenEvenPrimitiveProduct
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

/-! # The Beal signature (17,17,5) -/

@[expose] public section
namespace Proofs.Beal.Seventeen

open Finset DirichletCharacter NumberField SeventeenConductorSupport
open SeventeenCharacterCoordinates SeventeenZetaResidue SeventeenPrimitiveResidue
open SeventeenOddBernoulliValues SeventeenEvenPrimitiveProduct SeventeenParityValues
open SeventeenLogDistribution SeventeenCyclotomicUnitIndex
open scoped Classical ComplexConjugate
noncomputable section

private theorem log_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    logSum ψ⁻¹ = conj (logSum ψ) := by
  rw [logSum,logSum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal,←MulChar.star_apply']
  rfl

private theorem bernoulli_inverse {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    firstBernoulli ψ⁻¹ = conj (firstBernoulli ψ) := by
  rw [firstBernoulli,firstBernoulli,map_div₀,map_sum,map_natCast]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_natCast,←MulChar.star_apply']
  rfl

private theorem primitive_sign (χ : Character) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa only [Int.cast_neg,Int.cast_one] using
    χ.primitiveCharacter_apply_of_isCoprime (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩

private theorem even_value (χ : Character) (hn : χ ≠ 1) (he : χ.Even) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = ‖primitiveLog χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have parity : χ.primitiveCharacter⁻¹.Even := by
    change χ.primitiveCharacter⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)=1 from he,inv_one]
  have eq := even_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv] at eq
  change _ = ‖logSum χ.primitiveCharacter⁻¹‖ at eq
  rw [log_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem odd_value (χ : Character) (ho : χ.Odd) :
    Real.sqrt χ.conductor * ‖primitiveL χ 1‖ = Real.pi * ‖primitiveBernoulli χ‖ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn : χ ≠ 1 := fun eq => χ.not_even_and_odd ⟨eq ▸ even_one,ho⟩
  have parity : χ.primitiveCharacter⁻¹.Odd := by
    change χ.primitiveCharacter⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv',primitive_sign,show χ (-1)= -1 from ho,inv_neg,inv_one]
  have eq := odd_norm (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq))
    χ.primitiveCharacter_isPrimitive.inv parity
  rw [inv_inv,bernoulli_inverse,RCLike.norm_conj] at eq
  exact eq

private theorem roots_product :
    (∏ χ ∈ univ.erase (1 : Character), Real.sqrt χ.conductor) = Real.sqrt (5^48 * 17^60) := by
  have all : (∏ χ : Character, (χ.conductor:ℝ)) = 5^48 * 17^60 := by exact_mod_cast conductor_product
  have remove := mul_prod_erase univ (fun χ : Character => (χ.conductor:ℝ)) (mem_univ 1)
  simp only [conductor_one,Nat.cast_one,one_mul] at remove
  rw [←Real.sqrt_prod _ (fun _ _ => by positivity),remove,all]

/-- Evaluation of all 63 primitive factors at one with the actual field regulator. -/
theorem value_product : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = characterResidue := by
  let odds := univ.filter (fun χ : Character => χ.Odd)
  have disj : Disjoint odds evenChars := by
    apply disjoint_left.mpr
    intro χ h₁ h₂
    exact χ.not_even_and_odd ⟨(mem_filter.mp h₂).2.2,(mem_filter.mp h₁).2⟩
  have partition : odds ∪ evenChars = univ.erase 1 := by
    ext χ
    simp only [odds,evenChars,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => h.elim (fun o eq => χ.not_even_and_odd ⟨eq ▸ even_one,o⟩) And.left,fun n =>
      χ.even_or_odd.elim (fun e => Or.inr ⟨n,e⟩) Or.inl⟩
  let f (χ : Character) := Real.sqrt χ.conductor * ‖primitiveL χ 1‖
  have ev : ∏ χ ∈ evenChars, f χ = evenLogMagnitude / correction := by
    rw [←even_primitive_product]
    exact prod_congr rfl (fun χ h => even_value χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  have od : ∏ χ ∈ odds, f χ = Real.pi^32 * oddMagnitude := by
    rw [←odd_magnitude,←odd_count,←prod_const,←prod_mul_distrib]
    exact prod_congr rfl (fun χ h => odd_value χ (mem_filter.mp h).2)
  have combined : (∏ χ ∈ univ.erase (1:Character), f χ) =
      (Real.pi^32 * oddMagnitude) * (evenLogMagnitude / correction) := by
    rw [←partition,prod_union disj,ev,od]
  simp only [f,prod_mul_distrib,roots_product] at combined
  have pos : 0 < Real.sqrt (5^48 * 17^60) := by positivity
  rw [characterResidue]
  apply (eq_div_iff (mul_pos extra_positive pos).ne').mpr
  calc
    _ = (Real.sqrt (5^48*17^60) * ∏ χ ∈ univ.erase (1:Character), ‖primitiveL χ 1‖) * correction := by ring
    _ = _ := by rw [combined]; field_simp [extra_positive.ne']

theorem class_index : classNumber E = 6205 * orbitUnits.index :=
  index_formula_of_residue (SeventeenPrimitiveResidue.residue_magnitude.trans value_product)

/-- There is no nonzero primitive signed integer solution to a¹⁷+b¹⁷=c⁵. -/
theorem integer_excluded {a b c : ℤ} (nz : a*b*c ≠ 0) (prim : Int.gcd (Int.gcd a b) c = 1) :
    a^17+b^17 ≠ c^5 :=
  SeventeenClassConditional.integer_excluded (criterion_of_index_formula class_index) nz prim

/-- Every positive natural solution at this signature has a common prime divisor. -/
theorem common_divisor {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (equation : A^17+B^17=C^5) : 1 < Finset.gcd {A,B,C} id :=
  SeventeenClassConditional.common_divisor (criterion_of_index_formula class_index) ha hb hc equation

end
end Proofs.Beal.Seventeen
