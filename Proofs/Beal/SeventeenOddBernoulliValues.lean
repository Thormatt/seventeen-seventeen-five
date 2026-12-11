module

public import Proofs.Beal.SeventeenCharacterCoordinates
public import Proofs.Beal.SeventeenParityValues
import Mathlib.Tactic

/-! # The true odd primitive Bernoulli product at conductor 85 -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddBernoulliValues

open Finset DirichletCharacter ZMod SeventeenCharacterCoordinates SeventeenZetaResidue
open SeventeenParityValues SeventeenBernoulliProduct
open scoped Classical
noncomputable section

/-- A CRT lift, filling unused prime components by one. -/
private def liftUnit (p : Parameter) (a : ℕ) : ℕ :=
  (51*(if p.1.val = 0 then 1 else a) + 35*(if p.2.val = 0 then 1 else a)) % 85

private theorem lift_spec : ∀ (p : Parameter) (a : Fin 85), a.val.Coprime (level p) →
    (liftUnit p a.val).Coprime 85 ∧ a.val ≡ liftUnit p a.val [MOD level p] ∧
    exponent p (liftUnit p a.val) = exponent p a.val := by
  set_option maxRecDepth 10000 in
  decide +kernel

/-- The character at its true primitive conductor, including a unit there
which is divisible by a different prime of 85. -/
theorem primitive_value (χ : Character) {a : ℕ} (ha : a < 85) (primeTo : a.Coprime χ.conductor) :
    χ.primitiveCharacter (a : ZMod χ.conductor) = characterRoot^(exponent (parameter χ) a) := by
  let p := parameter χ
  let b := liftUnit p a
  obtain ⟨cop,cong,same⟩ := lift_spec p ⟨a,ha⟩ (by simpa [p,←conductor_eq] using primeTo)
  have hb : b < 85 := Nat.mod_lt _ (by decide)
  have unit : IsUnit (b : ZMod 85) := (ZMod.isUnit_iff_coprime ..).mpr cop
  have cast : (a : ZMod χ.conductor) = b := (ZMod.natCast_eq_natCast_iff ..).mpr
    (by simpa only [conductor_eq] using cong)
  rw [cast]
  have eq := χ.primitiveCharacter_apply_of_isCoprime cop.isCoprime
  simp only [Int.cast_natCast] at eq
  calc
    _ = χ (b : ZMod 85) := eq
    _ = _ := by rw [unit_value χ unit,ZMod.val_natCast_of_lt hb]; exact congrArg _ same

def primitiveBernoulli (χ : Character) : ℂ :=
  @firstBernoulli χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter

private theorem as_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    firstBernoulli χ = (∑ a ∈ range N, (a : ℂ)*χ (a : ZMod N)) / N := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [firstBernoulli,←Fin.sum_univ_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro j _
    change (j.val : ℂ) * χ j = (j.val : ℂ) * χ ((j.val : ℕ) : ZMod (N+1))
    rw [natCast_zmod_val]

def oddPair (i : Fin 32) : Parameter :=
  (⟨first i.val, (show ∀ x : Fin 32, first x.val < 4 by decide) i⟩,
   ⟨second i.val, (show ∀ x : Fin 32, second x.val < 16 by decide) i⟩)

def oddCharacter (i : Fin 32) : Character := parameter.symm (oddPair i)

theorem odd_parameter (i : Fin 32) : parameter (oddCharacter i) = oddPair i :=
  parameter.apply_symm_apply _

private theorem params_odd (i : Fin 32) : (oddCharacter i).Odd := by
  rw [odd_iff,odd_parameter]
  exact (show ∀ i : Fin 32, ((oddPair i).1.val + (oddPair i).2.val)%2=1 by decide) i

private theorem odd_injective : Function.Injective oddCharacter := by
  intro i j h
  have pair : oddPair i = oddPair j := parameter.symm.injective h
  apply (show Function.Injective oddPair by
    unfold Function.Injective
    decide +kernel)
  exact pair

private theorem odd_surjective (χ : Character) (hχ : χ.Odd) : ∃ i, oddCharacter i = χ := by
  obtain ⟨i,⟨h₁,h₂⟩,_⟩ := (odd_parameters (parameter χ).1 (parameter χ).2).mp ((odd_iff χ).mp hχ)
  refine ⟨i,parameter.injective ?_⟩
  rw [odd_parameter]
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

theorem odd_count : (univ.filter (fun χ : Character => χ.Odd)).card = 32 := by
  let f : Fin 32 → {χ : Character // χ.Odd} := fun i => ⟨oddCharacter i,params_odd i⟩
  have bij : Function.Bijective f := ⟨fun _ _ h => odd_injective (congrArg Subtype.val h), fun χ => by
    obtain ⟨i,eq⟩ := odd_surjective χ.val χ.property
    exact ⟨i,Subtype.ext eq⟩⟩
  simpa only [Fintype.card_subtype,Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective f bij)).symm

theorem bernoulli_value (i : Fin 32) :
    primitiveBernoulli (oddCharacter i) = bernoulli characterRoot i.val := by
  let χ := oddCharacter i
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have level_eq : χ.conductor = SeventeenBernoulliProduct.conductor i.val := by
    rw [conductor_eq,odd_parameter]
    rfl
  have exp_eq (a : ℕ) : exponent (parameter χ) a = exponentAt i.val a := by rw [odd_parameter]; rfl
  change firstBernoulli χ.primitiveCharacter = _
  rw [as_range,bernoulli,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,←level_eq]
  congr 1
  apply sum_congr rfl
  intro a ha
  by_cases cop : a.Coprime χ.conductor
  · rw [ite_eq_left cop,primitive_value χ ((mem_range.mp ha).trans_le
      (Nat.le_of_dvd (by decide : 0<85) χ.conductor_dvd_level)) cop,exp_eq]
  · rw [ite_eq_right cop,χ.primitiveCharacter.map_nonunit
      (fun h => cop ((ZMod.isUnit_iff_coprime ..).mp h)),mul_zero]

/-- Exact product of the actual odd primitive first Bernoulli numbers. -/
theorem actual_odd_product :
    (∏ χ ∈ univ.filter (fun χ : Character => χ.Odd), primitiveBernoulli χ) = 73 * 2^30 := by
  have eq := odd_product characterRoot eighth_power
  rw [←List.prod_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at eq
  refine Eq.trans ?_ eq
  symm
  apply prod_bij (fun i _ => oddCharacter i)
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,params_odd i⟩
  · exact fun _ _ _ _ h => odd_injective h
  · intro χ h
    obtain ⟨i,eq⟩ := odd_surjective χ (mem_filter.mp h).2
    exact ⟨i,mem_univ _,eq⟩
  · exact fun i _ => (bernoulli_value i).symm

theorem odd_magnitude :
    (∏ χ ∈ univ.filter (fun χ : Character => χ.Odd), ‖primitiveBernoulli χ‖) = oddMagnitude := by
  rw [←norm_prod,actual_odd_product,oddMagnitude,odd_product characterRoot eighth_power]

end
end Proofs.Beal.SeventeenOddBernoulliValues
