module

public import Proofs.Beal.SeventeenOrbitPlaces
public import Proofs.Beal.SeventeenCyclotomicUnitIndex
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import all Proofs.Beal.SeventeenOrbitPlaces
import Mathlib.Tactic

/-! # The regulator of the full-conductor units -/

@[expose] public section
namespace Proofs.Beal.SeventeenOrbitRegulator

open NumberField SeventeenConductorSupport SeventeenConductorUnits SeventeenOrbitPlaces
open SeventeenCyclotomicUnitIndex SeventeenRegulatorCofactor Finset Matrix
open scoped Classical
noncomputable section

local instance : AddCommGroup H := Additive.addCommGroup
local instance : Fintype H := Fintype.ofFinite _

private def size (v : InfinitePlace E) : U →* ℝ where
  toFun u := v (u:E)
  map_one' := by rw [NumberField.Units.coe_one,map_one]
  map_mul' u w := by rw [NumberField.Units.coe_mul,map_mul]

private theorem size_pos (v : InfinitePlace E) (u : U) : 0 < size v u :=
  InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)

private theorem same_class {g h : G} (c : exponent_class g = exponent_class h) :
    orbitUnit g / orbitUnit h ∈ NumberField.Units.torsion E := by
  apply (NumberField.Units.mem_torsion E).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have eq : size v (orbitUnit g) = size v (orbitUnit h) := by
    change ‖embedding (representative (-a)) (orbitUnit g : E)‖ =
      ‖embedding (representative (-a)) (orbitUnit h : E)‖
    rw [emb_unit,emb_unit]
    apply norm_invariant
    rw [class_mul,class_mul,c]
  change size v (orbitUnit g / orbitUnit h) = 1
  apply mul_right_cancel₀ (size_pos v (orbitUnit h)).ne'
  rw [←map_mul,div_mul_cancel,one_mul,eq]

/-- The product over all 32 chosen representatives is a torsion unit. -/
theorem orbit_product_torsion : (∏ b : H, unitAt b) ∈ NumberField.Units.torsion E := by
  apply (NumberField.Units.mem_torsion E).mpr
  intro v
  obtain ⟨a,rfl⟩ := placeEquiv.surjective v
  let v := placeEquiv a
  have shifted : (∑ b, logAt (b-a)) = 0 := ((Equiv.subRight a).sum_comp logAt).trans sum_logAt
  have sums : 2*(∑ b : H, Real.log (size v (unitAt b))) = 0 := by
    rw [Finset.mul_sum]
    convert shifted using 1
    apply Finset.sum_congr rfl
    intro b _
    change 2 * Real.log ((placeEquiv a) (unitAt b : E)) = _
    simpa only [place_mult,Nat.cast_ofNat] using weighted_log a b
  change size v (∏ b : H, unitAt b) = 1
  apply Real.eq_one_of_pos_of_log_eq_zero (size_pos ..)
  rw [map_prod,Real.log_prod (fun b _ => (size_pos v (unitAt b)).ne')]
  linarith

def family (e : Fin 32 ≃ H) (i : Fin (NumberField.Units.rank E)) : U :=
  unitAt (e (Fin.cast unit_rank i).succ)

private def generated (e : Fin 32 ≃ H) :=
  Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion E

/-- Any one representative may be omitted without changing the group modulo torsion. -/
theorem family_generates (e : Fin 32 ≃ H) :
    Subgroup.closure (Set.range (family e)) ⊔ NumberField.Units.torsion E = orbitUnits := by
  have sel (i : Fin 31) : unitAt (e i.succ) ∈ generated e := by
    apply (le_sup_left : _ ≤ generated e)
    apply Subgroup.subset_closure
    exact ⟨Fin.cast unit_rank.symm i,by simp [family]⟩
  have first : unitAt (e 0) ∈ generated e := by
    have all := (le_sup_right : NumberField.Units.torsion E ≤ generated e) orbit_product_torsion
    rw [←Equiv.prod_comp e unitAt,Fin.prod_univ_succ] at all
    exact ((generated e).mul_mem_cancel_right ((generated e).prod_mem fun i _ => sel i)).mp all
  have every (x : H) : unitAt x ∈ generated e := by
    obtain ⟨i,rfl⟩ := e.surjective x
    exact Fin.cases first sel i
  apply le_antisymm
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion E ≤ orbitUnits)
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    let g := representative (e (Fin.cast unit_rank i).succ)
    exact (le_sup_left : _ ≤ orbitUnits) (Subgroup.subset_closure
      ⟨⟨(g:ZMod 85).val,ZMod.val_coe_unit_coprime g⟩,rfl⟩)
  · refine sup_le ?_ (le_sup_right : NumberField.Units.torsion E ≤ generated e)
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨k,hk⟩,rfl⟩
    let g := ZMod.unitOfCoprime k hk
    have actual : factorUnit k hk = orbitUnit g := by
      apply Units.ext
      change 1-gen^k = 1-gen^(k%85)
      have per := pow_mod_orderOf gen k
      rw [←primGen.eq_orderOf] at per
      rw [per]
    change factorUnit k hk ∈ generated e
    rw [actual]
    let x := exponent_class g
    have rat : orbitUnit g / unitAt x ∈ NumberField.Units.torsion E :=
      same_class (rep_class x).symm
    have joined := (generated e).mul_mem ((le_sup_right : NumberField.Units.torsion E ≤ generated e) rat) (every x)
    rwa [div_mul_cancel] at joined

private def remainingPlaces (e : Fin 32 ≃ H) : Fin 31 ≃ {v : InfinitePlace E // v ≠ placeEquiv (e 0)} :=
  (finSuccAboveEquiv 0).trans ((e.trans placeEquiv).subtypeEquiv (fun _ => not_congr
    (e.trans placeEquiv).injective.eq_iff.symm))

private theorem remaining_apply (e : Fin 32 ≃ H) (i : Fin 31) :
    ((remainingPlaces e i).val) = placeEquiv (e i.succ) := rfl

private def logMatrix (e : Fin 32 ≃ H) : Matrix (Fin 31) (Fin 31) ℝ :=
  Matrix.of fun i j => logAt (e j.succ-e i.succ)

private theorem family_reg (e : Fin 32 ≃ H) :
    NumberField.Units.regOfFamily (family e) = |(logMatrix e).det| := by
  let d := remainingPlaces e
  let label := d.symm.trans (finCongr unit_rank.symm)
  rw [NumberField.Units.regOfFamily_eq_det (family e) (placeEquiv (e 0)) label]
  congr 1
  let M := Matrix.of fun i w : {v : InfinitePlace E // v ≠ placeEquiv (e 0)} =>
    (w.val.mult : ℝ) * Real.log (w.val (family e (label i) : E))
  have m : M.submatrix d d = (logMatrix e).transpose := by
    ext i j
    change (d j).val.mult * Real.log ((d j).val (family e (label (d i)) : E)) = logAt (e i.succ-e j.succ)
    have index : Fin.cast unit_rank (label (d i)) = i := by simp [label,finCongr]
    rw [family,index,remaining_apply]
    exact weighted_log _ _
  exact (Matrix.det_submatrix_equiv_self d M).symm.trans ((congrArg Matrix.det m).trans (Matrix.det_transpose _))

/-- The norm of the product of nontrivial character sums of the actual
logarithms equals 32 times the regulator and the actual orbit-unit index. -/
theorem orbit_regulator :
    ‖∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum (fun b => (logAt b : ℂ)) χ‖ =
      32 * NumberField.Units.regulator E * orbitUnits.index := by
  let e : Fin 32 ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_fin,real_exponents_card])
  have zero : (∑ b : H, (logAt b:ℂ)) = 0 := by exact_mod_cast sum_logAt
  have eq := conductor_minor (fun b => (logAt b:ℂ)) zero e
  let B := logMatrix e
  have mat : ((convolution (fun b => (logAt b:ℂ))).submatrix (fun i : Fin 31 => e i.succ)
      (fun j : Fin 31 => e j.succ)) = B.map Complex.ofRealHom := rfl
  have detmap : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det := (Complex.ofRealHom.map_det B).symm
  rw [mat,detmap] at eq
  rw [←eq,norm_mul]
  have hd : ‖Complex.ofRealHom B.det‖ = NumberField.Units.regOfFamily (family e) := by
    rw [family_reg]
    exact Complex.norm_real _
  rw [hd]
  have idx := NumberField.Units.regOfFamily_div_regulator (family e)
  rw [family_generates] at idx
  rw [(div_eq_iff (NumberField.Units.regulator_pos E).ne').mp idx]
  norm_num
  ring

end
end Proofs.Beal.SeventeenOrbitRegulator
