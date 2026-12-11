module

public import Proofs.Beal.SeventeenClassNumber
public import Proofs.Beal.SeventeenConductorUnits
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # The index of the conductor-85 cyclotomic units at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenCyclotomicUnitIndex

open NumberField SeventeenConductorSupport SeventeenConductorUnits
noncomputable section

/-- The full-conductor units 1 − ζᵃ, together with all torsion units. -/
def orbitUnits : Subgroup U :=
  Subgroup.closure (Set.range fun k : {a : ℕ // a.Coprime 85} => factorUnit k.val k.property) ⊔
    NumberField.Units.torsion E

private theorem factor_mem (a : ℕ) (h : a.Coprime 85) : factorUnit a h ∈ orbitUnits :=
  (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure ⟨⟨a,h⟩,rfl⟩)

private theorem basis_mem (i : Fin 32) : basisUnit i ∈ orbitUnits := by
  rw [basisUnit]
  split
  · apply (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    apply (CommGroup.mem_torsion _).mpr
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨5,by decide,Units.ext ?_⟩
    simp only [fifthRoot,Units.val_pow_eq_pow_val,IsUnit.unit_spec,Units.val_one,←pow_mul]
    exact primGen.pow_eq_one
  · split
    · exact orbitUnits.div_mem (factor_mem _ _) (factor_mem _ _)
    · exact orbitUnits.mul_mem (factor_mem _ _) (factor_mem _ _)

private theorem fifth_surjective : Function.Surjective (fun q : U ⧸ orbitUnits => q^5) := by
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective orbitUnits q
  obtain ⟨e,w,hu⟩ := representatives u
  have mem : word e ∈ orbitUnits := orbitUnits.prod_mem fun i _ => orbitUnits.pow_mem (basis_mem i) _
  use QuotientGroup.mk' orbitUnits w
  rw [hu,map_mul,map_pow]
  have trivial : QuotientGroup.mk' orbitUnits (word e) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
  rw [trivial]
  exact (_root_.one_mul ((QuotientGroup.mk' orbitUnits w)^5)).symm

/-- In a finitely generated abelian group on which fifth powers are
surjective, the group order is finite and prime to five. -/
private theorem card_prime_to_five (G : Type*) [CommGroup G] [Group.FG G]
    (surj : Function.Surjective fun g : G => g^5) : ¬5 ∣ Nat.card G := by
  let A := Additive G
  let : Module ℤ A := AddCommGroup.toIntModule A
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let I := Ideal.span ({(5:ℤ)} : Set ℤ)
  have top : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y,hy⟩ := surj x.toMul
    have eq : (5:ℤ) • (Additive.ofMul y : A) = x := by
      change Additive.ofMul (y^(5:ℤ)) = x
      simpa using congrArg Additive.ofMul hy
    rw [←eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r,hr,ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top top
  have nr : r ≠ 0 := by
    have h : (5:ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
    omega
  let : Finite A := Module.finite_of_fg_torsion A fun {x} =>
    ⟨⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr nr⟩,ann x Submodule.mem_top⟩
  let : Finite G := Finite.of_equiv A Additive.toMul
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have inj := Finite.injective_iff_surjective.mpr surj
  have g1 := inj (show g^5 = (1:G)^5 by rw [←hg,pow_orderOf_eq_one,one_pow])
  simp [g1] at hg

/-- The split-prime unit calculation suffices for the five-part of the
index, even though we have not computed the full index. -/
theorem index_prime_to_five : ¬5 ∣ orbitUnits.index := by
  rw [Subgroup.index_eq_card]
  exact card_prime_to_five _ fifth_surjective

theorem orbit_finite_index : orbitUnits.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (fun h => index_prime_to_five (h ▸ dvd_zero _))

/-- The conductor-85 regulator calculation need only establish the following
index formula to supply the ideal-class input used throughout the descent. -/
theorem criterion_of_index_formula (formula : classNumber E = 6205 * orbitUnits.index) :
    SeventeenClassCriterion.NoInvertedFiveTorsion := by
  apply SeventeenClassNumber.criterion_of_not_dvd
  rw [formula]
  rintro ⟨m,hm⟩
  have hd : 5 ∣ 1241 * orbitUnits.index := ⟨m, by omega⟩
  exact index_prime_to_five (((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_left (by decide))

end
end Proofs.Beal.SeventeenCyclotomicUnitIndex
