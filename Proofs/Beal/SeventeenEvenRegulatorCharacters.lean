module

public import Proofs.Beal.SeventeenLogDistribution
public import Proofs.Beal.SeventeenZetaResidue
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-! # The even logarithmic product at level 85 and the regulator characters -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenRegulatorCharacters

open Finset SeventeenOrbitPlaces SeventeenRegulatorCofactor SeventeenLogDistribution
open DirichletCharacter ZMod Complex
open scoped Classical
noncomputable section

local instance : AddCommGroup H := Additive.addCommGroup
local instance : Fintype H := Fintype.ofFinite _

abbrev Character := DirichletCharacter ℂ 85

private theorem class_one : exponent_class 1 = 0 := map_one (QuotientGroup.mk' S)
private theorem class_neg (g : G) : exponent_class ((-1)*g) = exponent_class g :=
  (class_eq ..).mpr (.inr rfl)

/-- A quotient character pulled back to all units and extended by zero. -/
def fullCharacter (φ : AddChar H ℂ) : Character :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun g : G => φ (exponent_class g)
      map_one' := by rw [class_one,φ.map_zero_eq_one]
      map_mul' := fun g h => by rw [class_mul,φ.map_add_eq_mul] })

theorem full_on_unit (φ : AddChar H ℂ) (g : G) :
    fullCharacter φ (g : ZMod 85) = φ (exponent_class g) := MulChar.ofUnitHom_coe _ _

theorem full_even (φ : AddChar H ℂ) : (fullCharacter φ).Even := by
  change fullCharacter φ ((-1:G) : ZMod 85) = 1
  rw [full_on_unit,show exponent_class (-1) = 0 by
    simpa only [mul_one,class_one] using class_neg (1:G),φ.map_zero_eq_one]

private theorem full_zero : fullCharacter 0 = 1 := by
  apply MulChar.ext
  intro g
  rw [full_on_unit]
  simp

theorem full_injective : Function.Injective fullCharacter := by
  intro φ ψ eq
  ext x
  have h := congrArg (fun χ : Character => χ (representative x : ZMod 85)) eq
  simpa only [full_on_unit,rep_class] using h

private theorem same_value {χ : Character} (he : χ.Even) {g h : G}
    (eq : exponent_class g = exponent_class h) : χ (g : ZMod 85) = χ (h : ZMod 85) := by
  rcases (class_eq ..).mp eq with rfl | rfl
  · rfl
  · change χ ((-1 : ZMod 85) * (h : ZMod 85)) = _
    rw [map_mul,show χ (-1)=1 from he,one_mul]

theorem full_surjective_even {χ : Character} (he : χ.Even) :
    ∃ φ, fullCharacter φ = χ := by
  let φ : AddChar H ℂ :=
    { toFun := fun x => χ (representative x : ZMod 85)
      map_zero_eq_one' := (same_value he ((rep_class 0).trans class_one.symm)).trans (map_one χ)
      map_add_eq_mul' := fun x y => by
        have eq : exponent_class (representative (x+y)) =
            exponent_class (representative x * representative y) := by simp [rep_class,class_mul]
        exact (same_value he eq).trans (map_mul χ _ _) }
  refine ⟨φ, MulChar.ext (fun g => ?_)⟩
  rw [full_on_unit]
  exact same_value he (rep_class (exponent_class g))

private theorem phase_std (a : ZMod 85) : stdAddChar a = phase a := by
  calc
    stdAddChar a = stdAddChar ((a.val:ℕ) : ZMod 85) := congrArg _ (natCast_zmod_val a).symm
    _ = exp (2 * Real.pi * I * (a.val:ℂ) / 85) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using (stdAddChar_coe (N:=85) (a.val:ℤ))
    _ = phase a := by rw [phase,root,← exp_nat_mul]; congr 1; ring

private theorem units_sum (χ : Character) :
    logSum χ = ∑ g : G, χ g * (Real.log ‖1-phase (g : ZMod 85)‖ : ℂ) := by
  rw [logSum]
  simp_rw [phase_std]
  symm
  apply Fintype.sum_of_injective (fun g : G => (g : ZMod 85)) Units.val_injective
  · intro a outside
    have non : ¬ IsUnit a := fun h => outside ⟨h.unit,h.unit_spec⟩
    rw [χ.map_nonunit non,zero_mul]
  · intro g
    rfl

private theorem fibre (x : H) :
    univ.filter (fun g : G => exponent_class g = x) =
      {representative x,(-1)*representative x} := by
  ext g
  simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,rep_class] using
    (class_eq g (representative x))

/-- The factor two in the place logarithm exactly accounts for the two signs. -/
theorem full_log (φ : AddChar H ℂ) :
    logSum (fullCharacter φ) = characterSum (fun x => (logAt x : ℂ)) φ := by
  rw [units_sum]
  simp_rw [full_on_unit]
  rw [←sum_fiberwise univ exponent_class]
  apply sum_congr rfl
  intro x _
  rw [fibre]
  have diff : representative x ≠ (-1)*representative x := by
    intro eq
    have h : (1:G) * representative x = (-1) * representative x := (one_mul _).trans eq
    exact (by decide : (1:G) ≠ -1) (mul_right_cancel h)
  rw [sum_insert (by simpa using diff),sum_singleton,class_neg,rep_class,
    norm_invariant (class_neg (representative x))]
  simp only [logAt, ofReal_mul,ofReal_ofNat]
  ring

/-- The actual product of all nontrivial even character logarithms has exactly
the magnitude used in the analytic residue calculation. -/
theorem even_product :
    (∏ χ ∈ univ.filter (fun χ : Character => χ ≠ 1 ∧ χ.Even), ‖logSum χ‖) =
      SeventeenZetaResidue.evenLogMagnitude := by
  rw [SeventeenZetaResidue.evenLogMagnitude,norm_prod]
  symm
  apply prod_bij (fun φ _ => fullCharacter φ)
  · intro φ h
    exact mem_filter.mpr ⟨mem_univ _,fun eq => (mem_erase.mp h).1 (full_injective (eq.trans full_zero.symm)),
      full_even φ⟩
  · intro _ _ _ _ eq
    exact full_injective eq
  · intro χ h
    obtain ⟨_,hn,he⟩ := mem_filter.mp h
    obtain ⟨φ,rfl⟩ := full_surjective_even he
    exact ⟨φ,mem_erase.mpr ⟨fun eq => hn (eq ▸ full_zero),mem_univ _⟩,rfl⟩
  · intro φ _
    rw [full_log]

end
end Proofs.Beal.SeventeenEvenRegulatorCharacters
