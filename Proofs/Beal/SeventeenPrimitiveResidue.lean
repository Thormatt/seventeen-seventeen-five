module

public import Proofs.Beal.SeventeenZetaFactorization
public import Proofs.Beal.SeventeenZetaResidue
import Mathlib.Tactic

/-! # The conductor-85 residue as the product of its nontrivial primitive L-values -/

@[expose] public section
namespace Proofs.Beal.SeventeenPrimitiveResidue

open Finset NumberField SeventeenConductorSupport SeventeenZetaFactorization
open DirichletCharacter Filter Set SeventeenZetaResidue
open scoped Classical Topology
noncomputable section

/-- Evaluate the representative at its own primitive conductor. -/
def primitiveL (χ : Character) (s : ℂ) : ℂ :=
  @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

private theorem trivial_factor (s : ℂ) : primitiveL 1 s = riemannZeta s := by
  have at_one (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (h : N = 1) :
      LFunction ψ s = riemannZeta s := by
    subst N
    rw [LFunction_modOne_eq]
  exact @at_one _ ⟨(1 : Character).conductor_ne_zero⟩ _ conductor_one

private theorem nontrivial_continuous (χ : Character) (h : χ ≠ 1) :
    ContinuousAt (primitiveL χ) 1 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have prim : χ.primitiveCharacter ≠ 1 := by
    intro eq
    exact h (by rw [←χ.changeLevel_primitiveCharacter, eq, map_one])
  exact (differentiableAt_LFunction _ 1 (.inr prim)).continuousAt

def nontrivialProduct (s : ℂ) : ℂ :=
  ∏ χ ∈ univ.erase (1 : Character), primitiveL χ s

/-- The pole comes entirely from the unique conductor-one factor. -/
theorem residue_product : (dedekindZeta_residue E : ℂ) = nontrivialProduct 1 := by
  have real_limit : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨real_limit, above.mono ?_⟩
    intro s hs
    simpa using hs.ne'
  have regular : ContinuousAt nontrivialProduct 1 :=
    tendsto_finsetProd _ fun χ h => nontrivial_continuous χ (mem_erase.mp h).1
  have limit := (riemannZeta_residue_one.comp punctured).mul (regular.tendsto.comp real_limit)
  apply tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT E)
  rw [←one_mul (nontrivialProduct 1)]
  refine limit.congr' (above.mono ?_)
  intro s hs
  change ((s:ℂ)-1) * riemannZeta s * nontrivialProduct s =
    ((s:ℂ)-1) * dedekindZeta E s
  rw [zeta_factorization (by simpa using hs), mul_assoc]
  change _ = _ * ∏ χ : Character, primitiveL χ s
  rw [←mul_prod_erase univ (fun χ : Character => primitiveL χ s) (mem_univ 1), trivial_factor]
  rfl

theorem residue_magnitude : dedekindZeta_residue E =
    ∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖ := by
  have eq := congrArg norm residue_product
  simpa [nontrivialProduct, norm_prod, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos E)] using eq

/-- An equality of finite real products supplies the arithmetic input for exponent 17. -/
theorem common_divisor_of_product
    (values : (∏ χ ∈ univ.erase (1 : Character), ‖primitiveL χ 1‖) = characterResidue)
    {A B C : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (eq : A^17 + B^17 = C^5) :
    1 < Finset.gcd {A,B,C} id :=
  SeventeenClassConditional.common_divisor (SeventeenCyclotomicUnitIndex.criterion_of_index_formula
    (index_formula_of_residue (residue_magnitude.trans values))) ha hb hc eq

end
end Proofs.Beal.SeventeenPrimitiveResidue
