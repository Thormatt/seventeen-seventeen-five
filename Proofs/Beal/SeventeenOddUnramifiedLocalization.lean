module

public import Proofs.Beal.SeventeenOddUnramifiedRelation
import all Proofs.Beal.SeventeenEvenLocalization
import all Proofs.Beal.SeventeenEvenGlobalFactors
import Mathlib.Tactic

/-! # Global and completed divisor classes for the odd unramified curve -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddUnramifiedLocalization

open SeventeenConductorSupport SeventeenCurveDescent SeventeenCurveLocalization SeventeenLocalBranchField
open SeventeenLocalCurveCharacter SeventeenLocalUnitReduction SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenOddUnramifiedDisk SeventeenOddUnramifiedRelation
open Polynomial
noncomputable section

def scale : globalBase := (32*17^3)⁻¹
def globalParam : globalBase := scale^2*globalD
def localParam : small := baseMap globalParam
def beta := branch .oddUnramified
def betaLocal := toField SeventeenOddUnramifiedRelation.branchA

theorem scale_ne : scale≠0 := by norm_num [scale]

theorem beta_scale : beta=(scale:E)*branch .oddRamified := by
  change 17*((1+z)/(1-z))/2=(32*17^3:E)⁻¹*(16*17^4*((1+z)/(1-z)))
  ring

theorem map_branch : embedding beta=betaLocal := by
  have eq := congrArg toField SeventeenOddUnramifiedRelation.branch_scale
  simp only [map_mul,map_pow,map_ofNat] at eq
  rw [beta_scale]
  change embedding ((32*17^3:E)⁻¹*branch .oddRamified)=_
  rw [map_mul,map_inv₀,map_mul,map_pow,map_ofNat,map_ofNat,SeventeenRamifiedGlobalStep.embedding_ramified_branch,eq]
  change (32*17^3:L)⁻¹*((32*17^3)*betaLocal)=betaLocal
  field_simp

theorem beta_square : beta^2=algebraMap globalBase E globalParam := by
  rw [beta_scale,mul_pow]
  rfl

theorem beta_local_square : betaLocal^2=algebraMap small L localParam := by
  change betaLocal^2=embedding (globalParam:E)
  rw [←map_branch,←map_pow]
  exact congrArg embedding beta_square

theorem local_param_value : localParam=smallDisk twist := by
  apply Subtype.ext
  change algebraMap small L localParam=diskMap twist
  rw [←beta_local_square,betaLocal,←map_pow,SeventeenOddUnramifiedRelation.branch_square]
  rfl

theorem global_nonsquare (x : globalBase) : x^2≠globalParam :=
  SeventeenEvenLocalization.twist_nonsquare scale_ne global_no_square x

theorem local_nonsquare (x : small) : x^2≠localParam := by
  rw [localParam,globalParam,map_mul,map_pow,parameter_map]
  exact SeventeenEvenLocalization.twist_nonsquare ((map_ne_zero baseMap).mpr scale_ne) no_branch x

instance globalIrred : Fact (Irreducible (branchPoly globalParam)) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) global_nonsquare⟩
instance localIrred : Fact (Irreducible (branchPoly localParam)) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide) local_nonsquare⟩
instance globalDed : IsDedekindDomain (Cover globalParam) :=
  cover_dedekind (fun h => global_nonsquare 0 (by rw [h,zero_pow (by decide : 2≠0)]))
instance localDed : IsDedekindDomain (Cover localParam) :=
  cover_dedekind (fun h => local_nonsquare 0 (by rw [h,zero_pow (by decide : 2≠0)]))

abbrev Global := Additive (ClassGroup (Cover globalParam))
abbrev Local := Additive (ClassGroup (Cover localParam))
def loc : Global →+ Local := (classMap baseMap (show baseMap globalParam=localParam by rfl)).toAdditive
def charG : ClassGroup (Cover globalParam) →* SeventeenUnitDetection.GlobalClasses := curveCharacter beta beta_square
def charL : ClassGroup (Cover localParam) →* (Lˣ ⧸ SeventeenLocalDivisionPoint.fifthPowers) := curveCharacter betaLocal beta_local_square

theorem character_loc (P : Global) : charL (loc P).toMul=SeventeenUnitDetection.localization (charG P.toMul) :=
  character_map baseMap (show baseMap globalParam=localParam by rfl) embedding.toRingHom rfl _
    beta_square _ beta_local_square map_branch P.toMul

def coordX (t : R) : small := smallDisk xOrigin+(smallDisk t)⁻¹^2
def coordY (t : R) : small := smallDisk (signedY t)/(smallDisk t)^5

theorem equation {t : R} (nt : t≠0) : (coordX t)^5=(coordY t)^2-localParam := by
  have h := congrArg diskMap (signedY_spec t).1
  simp only [rad,map_add,map_mul,map_pow,map_one] at h
  have nz : diskMap t≠0 := fun e => nt (diskMap_injective (e.trans (map_zero diskMap).symm))
  rw [local_param_value]
  apply Subtype.ext
  change (diskMap xOrigin+(diskMap t)⁻¹^2)^5=(diskMap (signedY t)/(diskMap t)^5)^2-diskMap twist
  field_simp [nz]
  linear_combination -h

def point (t : R) : Local := by
  classical
  exact Additive.ofMul (if h : t=0 then 1 else pointIdealClass (coordX t) (coordY t) (equation h))

def divisor : SeventeenDiskRelations.DiskSums →+ Local := FreeAbelianGroup.lift point

private theorem zeroOrdinate : signedY 0=1 := by
  symm
  apply (square_root_one five (rad 0) (rad_residue 0)).choose_spec.2
  simp [rad]

theorem point_character (t : R) : charL.toAdditive (point t)=SeventeenOddUnramifiedRelation.ordinary t := by
  classical
  by_cases nt : t=0
  · subst t
    have f : SeventeenOddUnramifiedRelation.factor false 0=1 := by
      apply Units.ext
      rw [SeventeenOddUnramifiedRelation.factor,IsUnit.unit_spec,SeventeenOddUnramifiedRelation.factorValue,zeroOrdinate]
      simp
    simp [point,SeventeenOddUnramifiedRelation.ordinary,f]
  · have nx : coordX t≠0 := by
      intro hx
      apply local_nonsquare (coordY t)
      have e := equation nt
      rw [hx,zero_pow (by decide)] at e
      linear_combination -e
    obtain ⟨u,hu,he⟩ := ordinary_point betaLocal beta_local_square (coordX t) (coordY t) (equation nt) nx
    change Additive.ofMul (charL (if _ : t=0 then 1 else _))=_
    have ev : charL (pointIdealClass (coordX t) (coordY t) (equation nt))=
        (QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers) u := he
    rw [dite_eq_right nt,ev]
    have nz : diskMap t≠0 := fun e => nt (diskMap_injective (e.trans (map_zero diskMap).symm))
    let v := Units.mk0 (diskMap t) nz
    let factor := SeventeenOddUnramifiedRelation.factor false t
    have eq : SeventeenLocalDivisionPoint.embedUnits factor=v^5*u := by
      apply Units.ext
      change toField (factor:SeventeenLocalFifthRoot.A)=(diskMap t)^5*(u:L)
      rw [hu]
      change toField (factor:SeventeenLocalFifthRoot.A)=
        (diskMap t)^5*(diskMap (signedY t)/(diskMap t)^5-betaLocal)
      simp only [factor,SeventeenOddUnramifiedRelation.factor,IsUnit.unit_spec,
        SeventeenOddUnramifiedRelation.factorValue,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_one,
        neg_one_mul,map_add,map_mul,map_pow,map_neg]
      change diskMap (signedY t)+ -betaLocal*(diskMap t)^5=_
      field_simp [nz]
      ring
    have kill : (QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers) (v^5)=1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨v,rfl⟩
    change unitClass u=unitClass (SeventeenLocalDivisionPoint.embedUnits factor)
    rw [eq]
    change Additive.ofMul ((QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers) u)=
      Additive.ofMul ((QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers) (v^5*u))
    rw [map_mul,kill]
    exact congrArg Additive.ofMul (_root_.one_mul ((QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers) u)).symm

theorem divisor_character (v : SeventeenDiskRelations.DiskSums) :
    charL.toAdditive (divisor v)=SeventeenOddUnramifiedRelation.readings v := by
  have eq : charL.toAdditive.comp divisor=SeventeenOddUnramifiedRelation.readings := by
    apply FreeAbelianGroup.lift_ext (β:=SeventeenLocalDivisionPoint.Classes)
    intro t
    simpa only [AddMonoidHom.comp_apply,divisor,FreeAbelianGroup.lift_apply_of,
      SeventeenOddUnramifiedRelation.readings] using point_character t
  exact DFunLike.congr_fun eq v

/-- The signed point of B288 belongs to the localization image. Its global
coordinates are W/u² and 17(a−b)/(2u⁵). -/
theorem global_point {a b u n : ℤ} {m : ℕ} {w : Integers}
    (pt : DiskPoint a b u n m w) (nu : u≠0) :
    point ((u:R)*(pt.scale:R))∈Set.range loc := by
  let T := (u:R)*(pt.scale:R)
  have un : (u:L)≠0 := by exact_mod_cast nu
  have vn : diskMap (pt.scale:R)≠0 := (pt.scale.isUnit.map diskMap).ne_zero
  have tn : diskMap T≠0 := by simpa only [T,map_mul,map_intCast] using mul_ne_zero un vn
  have nt : T≠0 := fun h => tn (h ▸ map_zero diskMap)
  obtain ⟨v,hv⟩ := integer_lift w
  let gx := v/(u:globalBase)^2
  let gy := 17*((a:globalBase)-b)/(2*(u:globalBase)^5)
  have mx : baseMap gx=coordX T := by
    simp only [gx,map_div₀,map_pow,map_intCast,hv]
    apply Subtype.ext
    have e := congrArg diskMap pt.abscissa
    simp only [map_mul,map_pow,map_add,map_one,map_intCast] at e
    change diskMap (ι five w)/(u:L)^2=diskMap xOrigin+(diskMap T)⁻¹^2
    rw [show diskMap T=(u:L)*diskMap (pt.scale:R) by simp only [T,map_mul,map_intCast]]
    field_simp [un,vn]
    linear_combination e
  have my : baseMap gy=coordY T := by
    simp only [gy,map_div₀,map_mul,map_pow,map_intCast,map_sub,map_ofNat]
    apply Subtype.ext
    change 17*((a:L)-b)/(2*(u:L)^5)=diskMap (signedY T)/(diskMap T)^5
    rw [pt.ordinate]
    simp only [T,map_mul,map_pow,map_intCast,map_sub,map_ofNat,SeventeenEvenGlobalFactors.half_map]
    field_simp [un,vn]
  have gc : gx^5=gy^2-globalParam := baseMap.injective (by
    rw [map_pow,map_sub,map_pow,show baseMap globalParam=localParam by rfl,mx,my]; exact equation nt)
  refine ⟨Additive.ofMul (pointIdealClass gx gy gc),?_⟩
  change Additive.ofMul (classMap baseMap _ (pointIdealClass gx gy gc))=point T
  classical
  unfold point
  rw [dite_eq_right nt,point_class_map baseMap _ _ _ gc _ _ (equation nt) mx my]

end
end Proofs.Beal.SeventeenOddUnramifiedLocalization
