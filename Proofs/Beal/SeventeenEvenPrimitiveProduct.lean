module

public import Proofs.Beal.SeventeenOddBernoulliValues
public import Proofs.Beal.SeventeenEvenRegulatorCharacters
import Mathlib.Tactic

/-! # Product of the true even logarithms at their primitive conductors -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenPrimitiveProduct

open Finset DirichletCharacter SeventeenCharacterCoordinates SeventeenZetaResidue
open SeventeenOddBernoulliValues SeventeenLogDistribution
open scoped Classical
noncomputable section

def evenChars : Finset Character := univ.filter (fun χ => χ ≠ 1 ∧ χ.Even)

def primitiveLog (χ : Character) : ℂ :=
  @logSum χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

def extra (χ : Character) : ℂ :=
  if χ.conductor = 5 then 1-χ.primitiveCharacter (17 : ZMod χ.conductor)
  else if χ.conductor = 17 then 1-χ.primitiveCharacter (5 : ZMod χ.conductor) else 1

private theorem distribute {d : ℕ} [NeZero d] (div : d ∣ 85) (hn : d ≠ 1)
    (ψ : DirichletCharacter ℂ d) :
    logSum (changeLevel div ψ) = (if d=5 then 1-ψ 17 else if d=17 then 1-ψ 5 else 1)*logSum ψ := by
  have h : ∀ k : Fin 86, k.val ∣ 85 → k.val ≠ 1 → k.val=5 ∨ k.val=17 ∨ k.val=85 := by decide
  have le := Nat.le_of_dvd (by decide : 0<85) div
  obtain hd|hd|hd := h ⟨d,by omega⟩ div hn <;> change d = _ at hd <;> subst d
  · simpa using from_five ψ
  · simpa using from_seventeen ψ
  · simp

theorem full_eq (χ : Character) (hn : χ ≠ 1) : logSum χ = extra χ * primitiveLog χ := by
  have h := @distribute _ ⟨χ.conductor_ne_zero⟩ χ.conductor_dvd_level
    (fun eq => hn (eq_one_iff_conductor_eq_one.mpr eq)) χ.primitiveCharacter
  rwa [χ.changeLevel_primitiveCharacter] at h

private def slots (p : Parameter) : Multiset ℕ :=
  if (p.1.val+p.2.val)%2 = 0 then
    if level p = 5 then {exponent p 17} else if level p = 17 then {exponent p 5} else 0
  else 0

private def evaluate (s : Multiset ℕ) : ℂ := (s.map (fun n => 1-characterRoot^n)).prod

private theorem term (χ : Character) :
    (if χ ≠ 1 ∧ χ.Even then extra χ else 1) = evaluate (slots (parameter χ)) := by
  by_cases he : χ.Even
  · have parity := (even_iff χ).mp he
    by_cases hn : χ = 1
    · subst χ
      simp [slots,parity,←conductor_eq,conductor_one,evaluate]
    · simp only [hn,ne_eq,not_false_eq_true,he,and_self,ite_true,slots,parity,←conductor_eq]
      unfold extra
      split_ifs with hd hf
      · have eq := primitive_value χ (a:=17) (by decide) (by rw [hd]; decide)
        rw [show (17:ZMod χ.conductor) = ((17:ℕ):ZMod χ.conductor) by norm_num,eq]
        simp [evaluate]
      · have eq := primitive_value χ (a:=5) (by decide) (by rw [hf]; decide)
        rw [show (5:ZMod χ.conductor) = ((5:ℕ):ZMod χ.conductor) by norm_num,eq]
        simp [evaluate]
      · simp [evaluate]
  · have parity := (even_iff χ).not.mp he
    simp [slots,parity,he,evaluate]

/-- The eight missing factors contribute exactly the correction in the residue. -/
theorem extra_product : (∏ χ ∈ evenChars, ‖extra χ‖) = correction := by
  have pooled (s : Finset Parameter) :
      (∏ p ∈ s, evaluate (slots p)) = evaluate (∑ p ∈ s, slots p) := by
    induction s using Finset.induction_on with
    | empty => simp [evaluate]
    | insert a s h ih =>
      rw [prod_insert h,sum_insert h,ih]
      simp [evaluate]
  have cert : (∑ p : Parameter, slots p) =
      ({8} + ((List.range 7).map fun i => (10*(i+1))%16 : List ℕ) : Multiset ℕ) := by decide +kernel
  rw [←norm_prod,evenChars,Finset.prod_filter]
  simp_rw [term]
  rw [parameter.prod_comp (fun p => evaluate (slots p)),pooled,cert]
  simp [correction,evaluate,List.map_map,Function.comp_def]

theorem extra_positive : 0 < correction := by
  rw [correction,SeventeenBernoulliProduct.even_correction characterRoot eighth_power]
  norm_num

/-- This is the even numerator in the primitive L-value formula. -/
theorem even_primitive_product :
    (∏ χ ∈ evenChars, ‖primitiveLog χ‖) = evenLogMagnitude / correction := by
  apply (eq_div_iff extra_positive.ne').mpr
  rw [←extra_product,←SeventeenEvenRegulatorCharacters.even_product]
  change _ = ∏ χ ∈ evenChars, ‖logSum χ‖
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro χ h
  rw [full_eq χ (mem_filter.mp h).2.1,norm_mul,mul_comm]

end
end Proofs.Beal.SeventeenEvenPrimitiveProduct
