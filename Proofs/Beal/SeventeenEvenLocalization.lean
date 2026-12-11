module

public import Proofs.Beal.SeventeenEvenDiskRelations
import Mathlib.Tactic

/-! # Global and completed divisor classes for the even curve -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenLocalization

open SeventeenConductorSupport SeventeenCurveDescent SeventeenCurveLocalization SeventeenLocalBranchField
open SeventeenLocalCurveCharacter SeventeenLocalUnitReduction SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenEvenEndpoint SeventeenEvenDiskDifference SeventeenEvenSampleCharacter SeventeenEvenGlobalFactors
open Polynomial
noncomputable section

def deltaG : globalBase := 2-globalTrace
def scale : globalBase := deltaG^3/(32*17^4)
def globalParam : globalBase := scale^2*globalD
def localParam : small := baseMap globalParam
def beta := branch .evenUnramified
def betaLocal := toField SeventeenEvenLocalCharacter.branchA

theorem scale_ne : scale≠0 := by
  have h := (delta_unit five).map diskMap
  have ne : deltaG≠0 := by
    intro he
    apply h.ne_zero
    change diskMap delta=0
    rw [←map_delta]
    change embedding (deltaG:E)=0
    rw [he,Subfield.coe_zero,map_zero]
  exact div_ne_zero (pow_ne_zero 3 ne) (by norm_num)

theorem beta_scale : beta=(scale:E)*branch .oddRamified := by
  change globalDelta^3*((1+z)/(1-z))/2=(globalDelta^3/(32*17^4))*(16*17^4*((1+z)/(1-z)))
  ring

theorem beta_square : beta^2=algebraMap globalBase E globalParam := by
  rw [beta_scale,mul_pow]
  rfl

theorem beta_local_square : betaLocal^2=algebraMap small L localParam := by
  change (toField SeventeenEvenLocalCharacter.branchA)^2=embedding (globalParam:E)
  rw [←map_branch,←map_pow]
  exact congrArg embedding beta_square

theorem local_param_value : localParam=smallDisk evenConstant := by
  apply Subtype.ext
  change algebraMap small L localParam=diskMap evenConstant
  rw [←beta_local_square,betaLocal,←map_pow,SeventeenEvenLocalCharacter.branch_square]
  rfl

private theorem twist_nonsquare {k : Type*} [Field k] {a r : k} (rn : r≠0)
    (no : ∀ x : k, x^2≠a) (x : k) : x^2≠r^2*a := by
  intro h
  apply no (x/r)
  rw [div_pow,div_eq_iff (pow_ne_zero 2 rn),h,mul_comm]

theorem global_nonsquare (x : globalBase) : x^2≠globalParam :=
  twist_nonsquare scale_ne global_no_square x

theorem local_nonsquare (x : small) : x^2≠localParam := by
  rw [localParam,globalParam,map_mul,map_pow,parameter_map]
  exact twist_nonsquare ((map_ne_zero baseMap).mpr scale_ne) no_branch x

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

def coordX (t : R) : small := smallDisk center+(smallDisk t)⁻¹^2
def coordY (t : R) : small := smallDisk (evenOrdinate t)/(smallDisk t)^5

theorem equation {t : R} (nt : t≠0) : (coordX t)^5=(coordY t)^2-localParam := by
  have h := congrArg diskMap (SeventeenEvenSampleCharacter.ordinate_spec t).1
  simp only [evenRadicand,map_add,map_mul,map_pow,map_one] at h
  have nz : diskMap t≠0 := fun e => nt (diskMap_injective (e.trans (map_zero diskMap).symm))
  rw [local_param_value]
  apply Subtype.ext
  change (diskMap center+(diskMap t)⁻¹^2)^5=(diskMap (evenOrdinate t)/(diskMap t)^5)^2-diskMap evenConstant
  field_simp [nz]
  linear_combination -h

def point (t : R) : Local := by
  classical
  exact Additive.ofMul (if h : t=0 then 1 else pointIdealClass (coordX t) (coordY t) (equation h))

def divisor : SeventeenDiskRelations.DiskSums →+ Local := FreeAbelianGroup.lift point

private theorem zeroOrdinate : evenOrdinate 0=1 := by
  symm
  apply (square_root_one five (evenRadicand 0) (normalized 0)).choose_spec.2
  simp [evenRadicand]

theorem point_character (t : R) : charL.toAdditive (point t)=SeventeenEvenLocalCharacter.ordinary t := by
  classical
  by_cases nt : t=0
  · subst t
    have f : SeventeenEvenLocalCharacter.factor false 0=1 := by
      apply Units.ext
      rw [SeventeenEvenLocalCharacter.factor,IsUnit.unit_spec,SeventeenEvenLocalCharacter.factorValue,zeroOrdinate]
      simp
    simp [point,SeventeenEvenLocalCharacter.ordinary,f]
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
    let factor := SeventeenEvenLocalCharacter.factor false t
    have eq : SeventeenLocalDivisionPoint.embedUnits factor=v^5*u := by
      apply Units.ext
      change toField (factor:SeventeenLocalFifthRoot.A)=(diskMap t)^5*(u:L)
      rw [hu]
      change toField (factor:SeventeenLocalFifthRoot.A)=
        (diskMap t)^5*(diskMap (evenOrdinate t)/(diskMap t)^5-betaLocal)
      simp only [factor,SeventeenEvenLocalCharacter.factor,IsUnit.unit_spec,
        SeventeenEvenLocalCharacter.factorValue,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_one,
        neg_one_mul,map_add,map_mul,map_pow,map_neg]
      change diskMap (evenOrdinate t)+ -betaLocal*(diskMap t)^5=_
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
    charL.toAdditive (divisor v)=SeventeenEvenDiskRelations.readings v := by
  have eq : charL.toAdditive.comp divisor=SeventeenEvenDiskRelations.readings := by
    apply FreeAbelianGroup.lift_ext (β:=SeventeenLocalDivisionPoint.Classes)
    intro t
    simpa only [AddMonoidHom.comp_apply,divisor,FreeAbelianGroup.lift_apply_of,
      SeventeenEvenDiskRelations.readings] using point_character t
  exact DFunLike.congr_fun eq v

private theorem from_global {t X Y : R} (st : Signed X Y t) (curve : Y^2=X^5+evenConstant)
    {gx gy : globalBase} (mx : baseMap gx=smallDisk X) (my : baseMap gy=smallDisk Y) :
    point t ∈ Set.range loc := by
  have nt : t≠0 := by
    intro h
    have e := st.square
    rw [h,zero_pow (by decide),mul_zero] at e
    exact zero_ne_one e
  have tn : diskMap t≠0 := fun e => nt (diskMap_injective (e.trans (map_zero diskMap).symm))
  have xeq : baseMap gx=coordX t := by
    rw [mx]
    apply Subtype.ext
    change diskMap X=diskMap center+(diskMap t)⁻¹^2
    have h := congrArg diskMap st.square
    simp only [map_mul,map_sub,map_pow,map_one] at h
    field_simp [tn]
    linear_combination h
  have yeq : baseMap gy=coordY t := by
    rw [my]
    apply Subtype.ext
    change diskMap Y=diskMap (evenOrdinate t)/(diskMap t)^5
    rw [←signed_ordinate st curve,map_mul,map_pow]
    field_simp [tn]
  have gc : gx^5=gy^2-globalParam := baseMap.injective (by
    rw [map_pow,map_sub,map_pow,show baseMap globalParam=localParam by rfl,xeq,yeq]; exact equation nt)
  refine ⟨Additive.ofMul (pointIdealClass gx gy gc),?_⟩
  change Additive.ofMul (classMap baseMap _ (pointIdealClass gx gy gc))=_
  unfold point
  rw [dite_eq_right nt,point_class_map baseMap _ _ _ gc _ _ (equation nt) xeq yeq]

theorem global_difference {a b u n : ℤ} {m : ℕ} {w : Integers} (ep : Endpoint a b u n m w)
    (sum : a+b=u^5) (nu : u≠0) {T U : R} (ht : Signed ep.X ep.Y T) (hu : Signed delta (baseY ep.sign) U) :
    point T-point U ∈ Set.range loc := by
  have md : baseMap deltaG=smallDisk delta := Subtype.ext map_delta
  obtain ⟨v,hv⟩ := integer_lift w
  let gx := deltaG*v/(u:globalBase)^2
  let gy := deltaG^3*((a:globalBase)-b)/(2*((a:globalBase)+b))
  have mx : baseMap gx=smallDisk ep.X := by
    simp only [gx,map_div₀,map_pow,map_mul,map_intCast,md,hv]
    apply Subtype.ext
    have q := congrArg diskMap ep.abscissa
    simp only [map_mul,map_pow,map_intCast] at q
    change diskMap delta*diskMap (ι five w)/(u:L)^2=diskMap (delta*ep.x)
    rw [map_mul,←q]
    field_simp [show (u:L)≠0 by exact_mod_cast nu]
  have my : baseMap gy=smallDisk ep.Y := Subtype.ext (map_solution ep sum nu)
  obtain ⟨p,hp⟩ := from_global ht ep.monic.1 (gx:=gx) (gy:=gy) mx my
  let bY := deltaG^3*(ep.sign:globalBase)/2
  have mb : baseMap bY=smallDisk (baseY ep.sign) := Subtype.ext (map_base ep.sign)
  obtain ⟨q,hq⟩ := from_global hu ep.monic.2.1 md mb
  exact ⟨p-q,by rw [map_sub,hp,hq]⟩

end
end Proofs.Beal.SeventeenEvenLocalization
