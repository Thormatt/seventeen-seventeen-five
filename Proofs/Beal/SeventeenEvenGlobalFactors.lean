module

public import Proofs.Beal.SeventeenEvenLocalCharacter
public import Proofs.Beal.SeventeenCurveLocalization
import all Proofs.Beal.SeventeenLocalCurveCharacter
import Mathlib.Tactic

/-! # Global fifth-root factors at the even endpoint and both ordinary basepoints -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenGlobalFactors

open SeventeenConductorSupport SeventeenLocalUnitReduction SeventeenEvenEndpoint
open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenLocalCurveCharacter
open SeventeenOcticSamples SeventeenEvenLocalCharacter
noncomputable section

def globalDelta : E := 2-(z+z⁻¹)
def baseOrd (s : ℤ) : E := globalDelta^3*s/2
def solutionOrd (a b : ℤ) : E := globalDelta^3*((a:E)-b)/(2*((a:E)+b))
def minusRoot : E := z^13*(1-z)
def plusRoot : E := z^3*(1-z)

private theorem zn : z≠0 := primitive_z.ne_zero (by decide)
private theorem wn : 1-z≠0 := sub_ne_zero.mpr (Ne.symm (primitive_z.ne_one (by decide)))

private theorem root13 : (z^13)^5=1/z^3 := by
  apply (eq_div_iff (pow_ne_zero 3 zn)).mpr
  rw [←pow_mul,←pow_add,show 13*5+3=17*4 by decide,pow_mul,primitive_z.pow_eq_one,one_pow]
private theorem root3 : (z^3)^5=1/z^2 := by
  apply (eq_div_iff (pow_ne_zero 2 zn)).mpr
  rw [←pow_mul,←pow_add,show 3*5+2=17 by decide,primitive_z.pow_eq_one]

private theorem delta_factor : globalDelta= -(1-z)^2/z := by
  unfold globalDelta
  field_simp [zn]
  ring

theorem branch_factor : branch .evenUnramified=globalDelta^3*(1+z)/(2*(1-z)) := by
  change globalDelta^3*((1+z)/(1-z))/2=_
  field_simp [wn]

/-- For the actual sign convention Y−β the positive basepoint uses exponent
3, and the negative basepoint exponent 13. Both roots live in the global field. -/
theorem base_fifths :
    baseOrd 1-branch .evenUnramified=plusRoot^5 ∧
    baseOrd (-1)-branch .evenUnramified=minusRoot^5 := by
  simp only [baseOrd,Int.cast_one,Int.cast_neg,branch_factor,delta_factor,plusRoot,minusRoot,
    mul_pow,root3,root13]
  constructor <;> field_simp [zn,wn] <;> ring

/-- After stripping an explicit fifth power the ordinary endpoint gives the
linear factor b+az. This holds even when one of the integers is zero. -/
theorem solution_factor {a b u : ℤ} (sum : a+b=u^5) (nu : u≠0) :
    solutionOrd a b-branch .evenUnramified=(minusRoot/(u:E))^5*((b:E)+a*z) := by
  have un : (u:E)≠0 := by exact_mod_cast nu
  have eq : (a:E)+b=(u:E)^5 := by exact_mod_cast sum
  have nz : (a:E)+b≠0 := eq ▸ pow_ne_zero 5 un
  simp only [solutionOrd,branch_factor,delta_factor,minusRoot,div_pow,mul_pow,root13]
  field_simp [zn,wn,nz,un]
  rw [←eq]
  ring

theorem map_delta : embedding globalDelta=diskMap delta := by
  simp only [globalDelta,map_sub,map_add,map_inv₀,map_ofNat,embedding_z,
    SeventeenCurveLocalization.local_trace,delta,traceLift]

private theorem half_map : diskMap half=1/2 := by
  have h := congrArg diskMap two_half
  simp only [map_mul,map_ofNat,map_one] at h
  exact (eq_div_iff (by norm_num : (2:L)≠0)).mpr ((mul_comm _ _).trans h)

theorem map_branch : embedding (branch .evenUnramified)=toField branchA := by
  have h := congrArg toField (SeventeenEvenSampleCharacter.branch_equations
    SeventeenLocalFifthRoot.inclusion SeventeenLocalFifthRoot.z17 quadratic).1
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,map_one] at h
  change 2*(1-localZ)*toField branchA=diskMap delta^3*(1+localZ) at h
  rw [branch_factor,map_div₀,map_mul,map_pow,map_delta,map_add,map_one,embedding_z,map_mul,
    map_ofNat,map_sub,map_one,embedding_z]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm (localZ_primitive.ne_one (by decide)))))).mpr
  exact h.symm.trans (mul_comm _ _)

theorem map_base (s : ℤ) : embedding (baseOrd s)=diskMap (baseY s) := by
  simp only [baseOrd,baseY,map_div₀,map_mul,map_pow,map_intCast,map_ofNat,map_delta,half_map]
  ring

theorem map_solution {a b u n : ℤ} {m : ℕ} {w : Integers} (P : Endpoint a b u n m w)
    (sum : a+b=u^5) (nu : u≠0) : embedding (solutionOrd a b)=diskMap P.Y := by
  have un : (u:L)≠0 := by exact_mod_cast nu
  have eq : (a:L)+b=(u:L)^5 := by exact_mod_cast sum
  have nz : (a:L)+b≠0 := eq ▸ pow_ne_zero 5 un
  have point := congrArg diskMap P.ordinate
  simp only [map_mul,map_sub,map_add,map_intCast] at point
  simp only [solutionOrd,Endpoint.Y,map_div₀,map_mul,map_pow,map_intCast,map_sub,map_add,map_ofNat,map_delta,half_map]
  field_simp [nz]
  linear_combination -(diskMap delta)^3*point

/-- The two actual local signed readings retain these exact global factors. -/
theorem endpoint_factors {a b u n : ℤ} {m : ℕ} {w : Integers} (P : Endpoint a b u n m w)
    (sum : a+b=u^5) (nu : u≠0) :
    diskMap P.Y-toField branchA=embedding ((minusRoot/(u:E))^5*((b:E)+a*z)) ∧
    ∃ r : E, r≠0 ∧ diskMap (baseY P.sign)-toField branchA=(embedding r)^5 := by
  constructor
  · rw [←map_solution P sum nu,←map_branch,←map_sub,solution_factor sum nu]
  · rcases P.sign_cases with h|h
    · refine ⟨plusRoot,mul_ne_zero (pow_ne_zero 3 zn) wn,?_⟩
      rw [h,←map_base,←map_branch,←map_sub,base_fifths.1,map_pow]
    · refine ⟨minusRoot,mul_ne_zero (pow_ne_zero 13 zn) wn,?_⟩
      rw [h,←map_base,←map_branch,←map_sub,base_fifths.2,map_pow]

/-- Subtracting the actual signed basepoint leaves exactly the class of b+az
in the completed descent field. Its explicit global fifth-root factor cancels. -/
theorem ordinary_difference {a b u n : ℤ} {m : ℕ} {w : Integers} (P : Endpoint a b u n m w)
    (sum : a+b=u^5) (nu : u≠0) {T U : R} (ha : SeventeenEvenDiskDifference.Signed P.X P.Y T)
    (hb : SeventeenEvenDiskDifference.Signed delta (baseY P.sign) U) :
    ordinary U=0 ∧ ∃ v : Lˣ, (v:L)=embedding ((b:E)+a*z) ∧ ordinary T-ordinary U=unitClass v := by
  obtain ⟨point,root,ne,base⟩ := endpoint_factors P sum nu
  obtain ⟨x,hx,ox⟩ := ordinary_affine ha P.monic.1
  obtain ⟨y,hy,oy⟩ := ordinary_affine hb P.monic.2.1
  let r := Units.mk0 (embedding root) ((map_ne_zero embedding).mpr ne)
  have ye : y=r^5 := Units.ext (hy.trans base)
  have zero : ordinary U=0 := by
    rw [oy,ye]
    exact class_pow_five r
  refine ⟨zero,?_⟩
  let f := minusRoot/(u:E)
  have fn : f≠0 := div_ne_zero (mul_ne_zero (pow_ne_zero 13 zn) wn) (by exact_mod_cast nu)
  let k := Units.mk0 (embedding f) ((map_ne_zero embedding).mpr fn)
  let v := x/k^5
  have he : x=v*k^5 := (div_mul_cancel x (k^5)).symm
  have read : (x:L)=(embedding f)^5*embedding ((b:E)+a*z) := by
    rw [hx,point,map_mul,map_pow]
  have coeff := congrArg (fun j : Lˣ => (j:L)) he
  change (x:L)=(v:L)*(embedding f)^5 at coeff
  refine ⟨v,mul_right_cancel₀ (pow_ne_zero 5 ((map_ne_zero embedding).mpr fn))
    (coeff.symm.trans (read.trans (mul_comm _ _))),?_⟩
  have neutral {V : Type} [AddGroup V] (v : V) : v-0=v := sub_zero v
  rw [zero,neutral (V:=SeventeenLocalDivisionPoint.Classes),ox,he]
  change unitClass (v*k^5)=unitClass v
  rw [class_mul,class_pow_five]
  have remove {V : Type} [AddGroup V] (v : V) : v+0=v := add_zero v
  exact remove (V:=SeventeenLocalDivisionPoint.Classes) _

end
end Proofs.Beal.SeventeenEvenGlobalFactors
