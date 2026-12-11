module

public import Proofs.Beal.SeventeenCurveLocalization
public import Proofs.Beal.ElevenLocalTorsion

/-! # The fixed classes of the quintic rotation -/

@[expose] public section
namespace Proofs.Beal.SeventeenRotationKernel

open Polynomial ElevenAffineRing ElevenMumfordReduce
open scoped nonZeroDivisors
noncomputable section
variable {k : Type*} [Field k] {c : k}

local notation "ι" => algebraMap k[X] (CoordinateRing c)

private theorem scalar_dvd {u v r : k[X]} (eqn : u ∣ branchPolynomial c-v^2)
    (hr : ι r ∈ mumfordIdeal c u v) : u∣r := by
  obtain ⟨w,hw⟩ := eqn
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hr
  have pair := congrArg (fun t : CoordinateRing c => t.re+t.im*v) h
  simp [QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega] at pair
  refine ⟨a.re+a.im*v+b.im*w,?_⟩
  linear_combination -pair+b.im*hw

private theorem scalar_dvd_scalar {p q : k[X]} (h : ι p ∣ ι q) : p∣q := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r.re,by simpa [QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
    using congrArg QuadraticAlgebra.re hr⟩

private theorem pair_norm {u v : k[X]} (smooth : Squarefree (branchPolynomial c))
    (two : (2:k)≠0) (cv : u∣branchPolynomial c-v^2) :
    mumfordIdeal c u v*mumfordIdeal c u (-v)=Ideal.span {ι u} := by
  obtain ⟨w,hw⟩ := cv
  rw [←conjIdeal_mumfordIdeal]
  exact mumfordIdeal_mul_conj smooth two hw.symm

set_option maxHeartbeats 650000 in
/-- Reduced ideals in the same class have associated abscissa polynomials.
No coprimality between the polynomial and the ordinate is required. -/
theorem reduced_abscissas [IsDedekindDomain (CoordinateRing c)] {u v s t : k[X]}
    (smooth : Squarefree (branchPolynomial c)) (two : (2:k)≠0)
    (un : u≠0) (sn : s≠0) (ud : u.natDegree≤2) (sd : s.natDegree≤2)
    (cu : u∣branchPolynomial c-v^2) (cs : s∣branchPolynomial c-t^2)
    (same : mumfordClass c u v=mumfordClass c s t) : Associated u s := by
  have prod : mumfordClass c u v*mumfordClass c s (-t)=1 := by
    rw [same]
    obtain ⟨w,hw⟩ := cs
    exact mumfordClass_mul_conj smooth two hw.symm
  rw [mumfordClass,mumfordClass,←map_mul,ClassGroup.mk0_eq_one_iff] at prod
  obtain ⟨f,hf⟩ := prod
  change mumfordIdeal c u v*mumfordIdeal c s (-t)=Ideal.span {f} at hf
  have hfbar := congrArg (Ideal.map (starRingEnd (CoordinateRing c))) hf
  rw [Ideal.map_mul] at hfbar
  change conjIdeal (mumfordIdeal c u v)*conjIdeal (mumfordIdeal c s (-t))=conjIdeal (Ideal.span {f}) at hfbar
  rw [conjIdeal_mumfordIdeal,conjIdeal_mumfordIdeal,neg_neg] at hfbar
  rw [conjIdeal,Ideal.map_span,Set.image_singleton] at hfbar
  have eqspan : Ideal.span {ι (u*s)}=Ideal.span {ι f.norm} := by
    rw [map_mul,QuadraticAlgebra.algebraMap_norm_eq_mul_star,←Ideal.span_singleton_mul_span_singleton,
      ←Ideal.span_singleton_mul_span_singleton,←pair_norm smooth two cu,←pair_norm smooth two cs]
    change _=Ideal.span {f}*Ideal.span {starRingEnd (CoordinateRing c) f}
    rw [←hf,←hfbar]
    ac_rfl
  have assoc := Ideal.span_singleton_eq_span_singleton.mp eqspan
  have norms := associated_of_dvd_dvd (scalar_dvd_scalar assoc.dvd) (scalar_dvd_scalar assoc.symm.dvd)
  have deg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated norms)
  rw [natDegree_mul un sn] at deg
  have im0 : f.im=0 := by
    by_contra hi
    have h := ElevenAffineNorm.natDegree_norm_of_im_ne_zero (c:=c) f hi
    omega
  have fre : f=ι f.re := QuadraticAlgebra.ext rfl (by simpa using im0)
  have fn : f.norm=f.re^2 := by conv_lhs => rw [fre,QuadraticAlgebra.norm_algebraMap]
  rw [fn,natDegree_pow] at deg
  have mem : f∈mumfordIdeal c u v*mumfordIdeal c s (-t) := hf ▸ Ideal.mem_span_singleton_self f
  have a : u∣f.re := scalar_dvd cu (by rw [←fre]; exact Ideal.mul_le_left mem)
  have b : s∣f.re := scalar_dvd (v:= -t) (by simpa using cs) (by rw [←fre]; exact Ideal.mul_le_right mem)
  have rn : f.re≠0 := by
    intro h
    have zero := norms.symm.dvd
    rw [fn,h,zero_pow (by decide),zero_dvd_iff] at zero
    exact mul_ne_zero un sn zero
  have da := natDegree_le_of_dvd a rn
  have db := natDegree_le_of_dvd b rn
  exact (associated_of_dvd_of_natDegree_le a rn (by omega)).trans
    (associated_of_dvd_of_natDegree_le b rn (by omega)).symm

section CurveRotation
open SeventeenCurveDescent
variable (d z : k) (hz : z^5=1)

def substitute (z : k) (p : k[X]) := p.comp (C z*X)

theorem scale_polynomial (p : k[X]) :
    scaleHom d z hz (atX d p)=atX d (substitute z p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simpa only [substitute,add_comp,map_add] using congrArg₂ (·+·) ha hb
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [substitute,mul_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
    have coef (s : k) : atX d (C s)=algebraMap k[X] _ (C s) := eval₂_C ..
    have xx : atX d X=x d := eval₂_X ..
    rw [coef,AlgHom.commutes,xx,scale_x,coef]

variable [IsDedekindDomain (Curve d)] [IsDedekindDomain (Cover d)]

def pairClass (u v : k[X]) := ClassGroup.mulEquiv (curveEquiv d).symm (mumfordClass (-d) u v)

theorem rotate_pair (u v : k[X]) :
    rotateClass z hz (pairClass d u v)=pairClass d (substitute z u) (substitute z v) := by
  unfold pairClass mumfordClass rotateClass
  rw [ClassGroup.mulEquiv_mk0,ClassGroup.map_mk0 (rotation d z hz).toRingHom (rotation d z hz).injective,
    ClassGroup.mulEquiv_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (rotation d z hz).toRingHom (Ideal.map (fromCurve d) (mumfordIdeal (-d) u v))=
    Ideal.map (fromCurve d) (mumfordIdeal (-d) _ _)
  simp only [mumfordIdeal,Ideal.map_span,Set.image_pair,map_sub,fromCurve_poly,fromCurve_y]
  have yy : (rotation d z hz).toRingHom (y d)=y d := (scaleHom d z hz).commutes X
  change Ideal.span {scaleHom d z hz (atX d u), (rotation d z hz).toRingHom (y d)-scaleHom d z hz (atX d v)}=_
  rw [scale_polynomial,scale_polynomial,yy]

end CurveRotation

section Local
open SeventeenCurveDescent SeventeenLocalBranchField

private theorem param_ne_zero : d≠0 := by
  intro h
  exact no_branch 0 (by simp [h])

local instance : IsDedekindDomain (Curve d) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr param_ne_zero)

/-- On the actual local ideal class group the rotation fixes only the identity. -/
theorem local_fixed (P : ClassGroup (Cover d)) (fix : rotateClass root root_primitive.pow_eq_one P=P) :
    P=1 := by
  let e := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,mon,deg,_,cu,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass d u v := (e.symm_apply_eq.mp rep)
  rw [pp,rotate_pair] at fix
  have same := e.injective fix.symm
  let s := substitute root u
  let t := substitute root v
  have h0 := root_primitive.ne_zero (by decide : 5≠0)
  have sd : s.natDegree=u.natDegree := by rw [show s=u.comp (C root*X) from rfl,natDegree_comp,
    natDegree_C_mul_X _ h0,mul_one]
  have sn : s≠0 := fun h => mon.ne_zero ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero h0)).mp h)
  have cv : u∣branchPolynomial (-d)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cu
  have ce : (branchPolynomial (-d)).comp (C root*X)=branchPolynomial (-d) := by
    simp only [branchPolynomial,sub_comp,pow_comp,X_comp,C_comp,mul_pow,←map_pow,root_primitive.pow_eq_one,
      map_one,one_mul]
  have cs := map_dvd (compRingHom (C root*X)) cv
  simp only [coe_compRingHom_apply,sub_comp,pow_comp,ce] at cs
  have assoc := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr param_ne_zero))
    two_ne_zero mon.ne_zero sn deg (sd ▸ deg) cv cs same
  obtain ⟨coef,hcoef⟩ := assoc
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp coef.isUnit
  rw [←ha] at hcoef
  have lc := congrArg leadingCoeff hcoef
  change _=(u.comp (C root*X)).leadingCoeff at lc
  rw [leadingCoeff_mul,mon.leadingCoeff,one_mul,leadingCoeff_C,leadingCoeff_comp (by rw [natDegree_C_mul_X _ h0]; decide),
    mon.leadingCoeff,one_mul,leadingCoeff_C_mul_X] at lc
  have ur : u.comp (C root*X)=C (root^u.natDegree)*u := by rw [←lc,mul_comm (C a) u]; exact hcoef.symm
  have u1 := fixed_mumford mon deg (by simpa [branchPolynomial] using cv) ur
  rw [pp,u1,pairClass,mumfordClass]
  change e _=1
  rw [←map_one e]
  apply congrArg e
  rw [ClassGroup.mk0_eq_one_iff]
  change (mumfordIdeal (-d) 1 v).IsPrincipal
  have top : mumfordIdeal (-d) 1 v=⊤ := by simp [mumfordIdeal,Ideal.span_insert]
  rw [top]
  exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩

theorem local_rotation_injective :
    Function.Injective (fun P : ClassGroup (Cover d) => P/rotateClass root root_primitive.pow_eq_one P) := by
  intro P Q eq
  apply div_eq_one.mp
  apply local_fixed
  rw [_root_.map_div]
  let r := rotateClass (d:=d) root root_primitive.pow_eq_one
  change P/r P=Q/r Q at eq
  change r P/r Q=P/Q
  exact (div_eq_div_iff_div_eq_div.mp eq).symm

private theorem substitute_twice (a b : small) (p : small[X]) :
    substitute a (substitute b p)=substitute (b*a) p := by
  simp only [substitute,comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul]

private theorem substitute_fifth (p : small[X]) :
    substitute root (substitute root (substitute root (substitute root (substitute root p))))=p := by
  simp only [substitute_twice]
  rw [show root*root*root*root*root=root^5 by ring,root_primitive.pow_eq_one]
  simp [substitute]

abbrev localRotation := rotateClass (d:=d) root root_primitive.pow_eq_one

theorem local_fifth_rotation (P : ClassGroup (Cover d)) :
    localRotation (localRotation (localRotation (localRotation (localRotation P))))=P := by
  let e := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,_,_,_,_,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass d u v := e.symm_apply_eq.mp rep
  rw [pp]
  simp only [localRotation,rotate_pair,substitute_fifth]

/-- The product of the five rotated classes is itself fixed by rotation. -/
theorem local_orbit_product (P : ClassGroup (Cover d)) :
    P*localRotation P*localRotation (localRotation P)*localRotation (localRotation (localRotation P))*
      localRotation (localRotation (localRotation (localRotation P)))=1 := by
  apply local_fixed
  change localRotation _=_
  simp only [map_mul,local_fifth_rotation]
  ac_rfl

abbrev LocalGroup := Additive (ClassGroup (Cover d))
abbrev localRotate : LocalGroup →+ LocalGroup := localRotation.toAdditive

theorem local_five_injective : Function.Injective (fun P : LocalGroup => (5:ℕ) • P) := by
  let f (P : LocalGroup) := P-localRotate P
  have inj : Function.Injective f := fun _ _ h =>
    Additive.toMul.injective (local_rotation_injective (congrArg Additive.toMul h))
  have cancel (P : LocalGroup) (h : f P=0) : P=0 := inj (by simpa [f] using h)
  intro P Q eq
  let Z := P-Q
  have h0 : (5:ℕ) • Z=0 := by simp only [Z,nsmul_sub,eq,sub_self]
  have step (A : LocalGroup) (ha : (5:ℕ) • A=0) : (5:ℕ) • localRotate A=0 := by
    rw [←map_nsmul,ha,map_zero]
  have h1 := step _ h0
  have h2 := step _ h1
  have h3 := step _ h2
  have orb : Z+localRotate Z+localRotate (localRotate Z)+localRotate (localRotate (localRotate Z))+
      localRotate (localRotate (localRotate (localRotate Z)))=0 := local_orbit_product Z.toMul
  have fourth : f (f (f (f Z)))=0 := by
    simp only [f,map_sub]
    linear_combination (norm := abel) orb-h1+h2-h3
  exact sub_eq_zero.mp (cancel _ (cancel _ (cancel _ (cancel _ fourth))))

/-- Mapping ideals by the fourth power of the ring automorphism sends the
geometric abscissa to its product with the chosen fifth root. -/
def geometricRotate : LocalGroup →+ LocalGroup :=
  localRotate.comp (localRotate.comp (localRotate.comp localRotate))

private theorem geometric_pair (u v : small[X]) :
    (geometricRotate (Additive.ofMul (pairClass d u v))).toMul=
      pairClass d (substitute root⁻¹ u) (substitute root⁻¹ v) := by
  change localRotation (localRotation (localRotation (localRotation (pairClass d u v))))=_
  simp only [localRotation,rotate_pair,substitute_twice]
  have h : root*root*root*root=root⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [show root*root*root*root*root=root^5 by ring,root_primitive.pow_eq_one])
  rw [h]

theorem geometric_orbit (P : LocalGroup) :
    P+geometricRotate P+geometricRotate (geometricRotate P)+geometricRotate (geometricRotate (geometricRotate P))+
      geometricRotate (geometricRotate (geometricRotate (geometricRotate P)))=0 := by
  have drop (T : LocalGroup) : localRotate (localRotate (localRotate (localRotate (localRotate T))))=T :=
    local_fifth_rotation T.toMul
  simp only [geometricRotate,AddMonoidHom.comp_apply,drop]
  have orig : P+localRotate P+localRotate (localRotate P)+localRotate (localRotate (localRotate P))+
      localRotate (localRotate (localRotate (localRotate P)))=0 := local_orbit_product P.toMul
  convert orig using 1
  abel

structure Reduced (P : LocalGroup) where
  u : small[X]
  v : small[X]
  monic : u.Monic
  degree : u.natDegree≤2
  onCurve : u∣branchPolynomial (-d)-v^2
  represents : P.toMul=pairClass d u v

def reduced (P : LocalGroup) : Reduced P := Classical.choice (by
  let e := ClassGroup.mulEquiv (curveEquiv d).symm
  obtain ⟨u,v,mon,deg,_,cu,h⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P.toMul)
  exact ⟨⟨u,v,mon,deg,by simpa only [neg_sub] using dvd_neg.mpr cu,e.symm_apply_eq.mp h⟩⟩)

theorem geometric_abscissa (P : LocalGroup) :
    (reduced (geometricRotate P)).u=rotatedU (reduced P).u := by
  let A := reduced P
  let B := reduced (geometricRotate P)
  let e := ClassGroup.mulEquiv (curveEquiv d).symm
  let s := substitute root⁻¹ A.u
  let t := substitute root⁻¹ A.v
  have image : (geometricRotate P).toMul=pairClass d s t := by
    have pRep : P=Additive.ofMul (pairClass d A.u A.v) := A.represents
    rw [pRep]; exact geometric_pair _ _
  have same := e.injective (B.represents.symm.trans image)
  have hn := root_primitive.ne_zero (by decide : 5≠0)
  have ni := inv_ne_zero hn
  have di : (C root⁻¹*X : small[X]).natDegree=1 := natDegree_C_mul_X _ ni
  have sd : s.natDegree=A.u.natDegree := by simp only [s,substitute,natDegree_comp,di,mul_one]
  have sn : s≠0 := fun h => A.monic.ne_zero ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ni)).mp h)
  have ce : (branchPolynomial (-d)).comp (C root⁻¹*X)=branchPolynomial (-d) := by
    simp only [branchPolynomial,sub_comp,pow_comp,X_comp,C_comp,mul_pow,←map_pow,inv_pow,
      root_primitive.pow_eq_one,inv_one,map_one,one_mul]
  have curve := map_dvd (compRingHom (C root⁻¹*X)) A.onCurve
  simp only [coe_compRingHom_apply,sub_comp,pow_comp,ce] at curve
  have assoc := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr param_ne_zero))
    two_ne_zero B.monic.ne_zero sn B.degree (sd ▸ A.degree) B.onCurve curve same
  have m : (rotatedU A.u).Monic := by
    change (C (root^A.u.natDegree)*s).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,show s=A.u.comp (C root⁻¹*X) from rfl,
      leadingCoeff_comp (by rw [di]; decide),A.monic.leadingCoeff,one_mul,leadingCoeff_C_mul_X,
      ←mul_pow,mul_inv_cancel₀ hn,one_pow]
  apply eq_of_monic_of_associated B.monic m
  exact assoc.trans (associated_unit_mul_left s _ ((isUnit_C.mpr (pow_ne_zero _ hn).isUnit))).symm

/-- The local rotation data in the ramified argument are realized on the
actual class group. Mapping ideals uses the inverse substitution in the
affine ring when the geometric abscissa is multiplied by the root. -/
def localMumford : MumfordRotation LocalGroup where
  u P := (reduced P).u
  v P := (reduced P).v
  rotate := geometricRotate
  monic P := (reduced P).monic
  degree P := (reduced P).degree
  onCurve P := by simpa [branchPolynomial] using (reduced P).onCurve
  identity P hu := by
    apply Additive.toMul.injective
    rw [(reduced P).represents,hu,pairClass]
    change ClassGroup.mulEquiv _ _=1
    rw [←map_one (ClassGroup.mulEquiv (curveEquiv d).symm)]
    apply congrArg _
    rw [mumfordClass,ClassGroup.mk0_eq_one_iff]
    change (mumfordIdeal (-d) 1 _).IsPrincipal
    simp only [mumfordIdeal,map_one,Ideal.span_insert,Ideal.span_singleton_one,top_sup_eq]
    exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩
  rotate_u := geometric_abscissa
  orbitSum := geometric_orbit

open SeventeenCurveLocalization in
theorem geometric_localizes (P : ClassGroup (Cover globalD)) :
    let r := rotateClass (d:=globalD) globalRoot globalRoot_fifth
    Additive.ofMul (localize (r (r (r (r P)))))=localMumford.rotate (Additive.ofMul (localize P)) := by
  change Additive.ofMul _=Additive.ofMul _
  apply congrArg Additive.ofMul
  simp only [rotation_localize]
  rfl

theorem geometric_kernel (P : LocalGroup) :
    localCharacter (P-localMumford.rotate P).toMul=1 := by
  change localCharacter (P.toMul/localRotation (localRotation (localRotation (localRotation P.toMul))))=1
  rw [_root_.map_div]
  have invariant (Q : ClassGroup (Cover d)) : localCharacter (localRotation Q)=localCharacter Q :=
    character_rotate _ local_branch_square root root_primitive.pow_eq_one Q
  rw [invariant,invariant,invariant,invariant,div_self']

end Local
end
end Proofs.Beal.SeventeenRotationKernel
