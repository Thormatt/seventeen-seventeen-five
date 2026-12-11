module

public import Proofs.Beal.SeventeenOrbitRegulator
public import Proofs.Beal.SeventeenBernoulliProduct
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! # The conductor-85 residue required by the exponent-17 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenZetaResidue

open NumberField SeventeenConductorSupport SeventeenOrbitPlaces SeventeenRegulatorCofactor
open SeventeenBernoulliProduct SeventeenCyclotomicUnitIndex Filter Set
open scoped Classical Topology
noncomputable section

local instance : AddCommGroup H := Additive.addCommGroup
local instance : Fintype H := Fintype.ofFinite _

def characterRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 16)

theorem eighth_power : characterRoot ^ 8 = -1 := by
  rw [characterRoot,←Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (8:ℂ)*(2 * (Real.pi:ℂ) * Complex.I / 16) = (Real.pi:ℂ)*Complex.I by ring]
  exact Complex.exp_pi_mul_I

theorem field_data : InfinitePlace.nrRealPlaces E = 0 ∧ InfinitePlace.nrComplexPlaces E = 32 ∧
    NumberField.Units.torsionOrder E = 170 ∧ (discr E).natAbs = 5^48 * 17^60 := by
  refine ⟨IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2<85),
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 85 E).trans (by decide),
    (IsCyclotomicExtension.Rat.torsionOrder_eq (n:=85) (K:=E)).trans (by decide),?_⟩
  exact (IsCyclotomicExtension.Rat.natAbs_discr 85 E).trans (by decide +kernel)

def oddMagnitude : ℝ := ‖((List.finRange 32).map fun i => bernoulli characterRoot i.val).prod‖

def evenLogMagnitude : ℝ :=
  ‖∏ χ ∈ Finset.univ.erase (0 : AddChar H ℂ), characterSum (fun x => (logAt x:ℂ)) χ‖

def correction : ℝ :=
  ‖(1-characterRoot^8)*((List.range 7).map fun i => 1-characterRoot^((10*(i+1))%16)).prod‖

/-- The candidate residue expressed solely in explicit character sums,
their elementary correction factors, and the conductor discriminant. -/
def characterResidue : ℝ :=
  Real.pi^32 * oddMagnitude * evenLogMagnitude / (correction * Real.sqrt (5^48 * 17^60))

theorem index_formula_of_residue
    (analytic : dedekindZeta_residue E = characterResidue) :
    classNumber E = 6205 * orbitUnits.index := by
  obtain ⟨real,complex,roots,disc⟩ := field_data
  have ds : |(discr E:ℝ)| = (5:ℝ)^48 * 17^60 := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast disc
  have odd : oddMagnitude = 73*2^30 := by
    rw [oddMagnitude,odd_product characterRoot eighth_power]
    norm_num [norm_pow,norm_mul]
  have even : correction = 16 := by
    rw [correction,even_correction characterRoot eighth_power]
    norm_num
  have logs : evenLogMagnitude = 32*NumberField.Units.regulator E*orbitUnits.index :=
    SeventeenOrbitRegulator.orbit_regulator
  rw [dedekindZeta_residue_def,real,complex,roots,ds,characterResidue,odd,even,logs] at analytic
  let s : ℝ := Real.sqrt (5^48 * 17^60)
  let r := NumberField.Units.regulator E
  have sp : 0 < s := by dsimp [s]; positivity
  have rp : 0 < r := NumberField.Units.regulator_pos E
  change 2^0*(2*Real.pi)^32*r*(classNumber E:ℝ)/((170:ℝ)*s) =
    Real.pi^32*(73*2^30)*(32*r*(orbitUnits.index:ℝ))/(16*s) at analytic
  have cross := (div_eq_div_iff (by positivity : (170:ℝ)*s ≠ 0) (by positivity : (16:ℝ)*s ≠ 0)).mp analytic
  have diff : ((classNumber E:ℝ)-6205*(orbitUnits.index:ℝ))*(16*s*2^32*Real.pi^32*r) = 0 := by
    linear_combination cross
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right (by positivity))
  exact_mod_cast eq

/-- A right-hand limit for the actual ideal-counting zeta series supplies
the only remaining premise in this formulation. -/
theorem common_divisor_of_limit
    (analytic : Tendsto (fun s : ℝ => (s-1) * dedekindZeta E s) (𝓝[>] 1) (𝓝 (characterResidue:ℂ)))
    {A B C : ℕ} (ha : A≠0) (hb : B≠0) (hc : C≠0) (eq : A^17+B^17=C^5) :
    1 < Finset.gcd {A,B,C} id := by
  have limit := tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT E) analytic
  exact SeventeenClassConditional.common_divisor
    (criterion_of_index_formula (index_formula_of_residue (Complex.ofReal_injective limit))) ha hb hc eq

end
end Proofs.Beal.SeventeenZetaResidue
