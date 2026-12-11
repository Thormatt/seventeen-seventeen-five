module

public import Proofs.Beal.SeventeenReducedCharacter
public import Mathlib.LinearAlgebra.Vandermonde

/-! # From a function norm to a global isogeny lift -/

@[expose] public section
namespace Proofs.Beal.SeventeenCyclicIdealLift

open Polynomial SeventeenCurveDescent SeventeenCurveLocalization
open scoped nonZeroDivisors
noncomputable section

def orbit {A : Type*} [CommMonoid A] (f : A → A) (a : A) :=
  a*f a*f (f a)*f (f (f a))*f (f (f (f a)))

section CoverNorm
variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r 5)
local notation "ι" => algebraMap k[X] (Cover d)
local notation "rot" => scaleHom d r hr.pow_eq_one

private theorem rot_x (n : ℕ) : (rot^n) (x d)=ι (C (r^n))*x d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,map_mul,AlgHom.commutes,scale_x,←mul_assoc,
      ←map_mul,←map_mul,←pow_succ]

theorem order_five : rot^5=1 := by
  apply (basis d).algHom_ext
  change (rot^5) (x d)=x d
  rw [rot_x d r hr,hr.pow_eq_one,map_one,map_one,one_mul]

local instance coverFree : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance coverFinite : Module.Finite k[X] (Cover d) := (basis d).finite
variable [IsDedekindDomain (Cover d)]

private theorem x_ne_zero : x d≠0 := by
  intro x0
  have h := x_fifth d
  rw [x0,zero_pow (by decide)] at h
  have : branchPoly d=0 := (FaithfulSMul.algebraMap_injective k[X] (Cover d)) (h.symm.trans (map_zero ι).symm)
  exact X_pow_sub_C_ne_zero (by decide : 0<2) d this

/-- Diagonalizing multiplication in the five distinct evaluation rows gives
the element norm as the product over the actual cyclic action. -/
theorem element_orbit (z : Cover d) : ι (Algebra.norm k[X] z)=orbit rot z := by
  classical
  let B := fiveBasis d
  let nodes (i : Fin 5) := (rot^i.val) (x d)
  let V := Matrix.vandermonde nodes
  let M := RingHom.mapMatrix ι (Algebra.leftMulMatrix B z)
  let D := Matrix.diagonal fun i : Fin 5 => (rot^i.val) z
  have nd : Function.Injective nodes := by
    intro i j h
    change (rot^i.val) (x d)=(rot^j.val) (x d) at h
    rw [rot_x d r hr,rot_x d r hr] at h
    have eq := (FaithfulSMul.algebraMap_injective k[X] (Cover d)) (mul_right_cancel₀ (x_ne_zero d) h)
    exact Fin.ext (hr.pow_inj i.isLt j.isLt (C_injective eq))
  have vn : V.det≠0 := Matrix.det_vandermonde_ne_zero_iff.mpr nd
  have values (i : Fin 5) (a : Cover d) :
      (rot^i.val) a = ∑ b, ι (B.repr a b)*nodes i^b.val := by
    conv_lhs => rw [←B.sum_repr a]
    simp only [map_sum,Algebra.smul_def,map_mul,AlgHom.commutes]
    apply Finset.sum_congr rfl
    intro b _
    rw [show B b=x d^b.val from basis_val d b,map_pow]
  have eq : V*M=D*V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [D,Matrix.diagonal_mul, V,Matrix.vandermonde_apply,M,RingHom.mapMatrix_apply,
      Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
    calc
      _=(rot^i.val) (z*B j) := by rw [values]; apply Finset.sum_congr rfl; intro b _; exact mul_comm _ _
      _=_ := by rw [map_mul,show B j=x d^j.val from basis_val d j,map_pow]
  have det := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm D.det] at det
  have finish := mul_left_cancel₀ vn det
  rw [Algebra.norm_eq_matrix_det B,RingHom.map_det]
  change M.det=_
  rw [finish,Matrix.det_diagonal]
  simp [orbit,Fin.prod_univ_succ,Fin.val_succ,pow_succ',mul_assoc]

def turnIdeal := Ideal.mapHom (rotation d r hr.pow_eq_one).toRingHom

omit [IsDedekindDomain (Cover d)] in
theorem ideal_principal (a : Cover d) :
    turnIdeal d r hr (Ideal.span {a})=Ideal.span {rot a} := by
  change Ideal.map _ _=_
  rw [Ideal.map_span,Set.image_singleton]
  rfl

omit [IsDedekindDomain (Cover d)] in
private theorem orbit_principal (a : Cover d) :
    orbit (turnIdeal d r hr) (Ideal.span {a})=Ideal.span {orbit rot a} := by
  simp only [orbit,ideal_principal,Ideal.span_singleton_mul_span_singleton]

omit [IsDedekindDomain (Cover d)] in
private theorem orbit_mul (I J : Ideal (Cover d)) :
    orbit (turnIdeal d r hr) (I*J)=orbit (turnIdeal d r hr) I*orbit (turnIdeal d r hr) J := by
  simp only [orbit,map_mul]
  ac_rfl

theorem norm_le_orbit (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map ι≤orbit (turnIdeal d r hr) I := by
  rw [Ideal.map_relNorm]
  apply Ideal.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change ι (Algebra.intNorm k[X] (Cover d) z)∈_
  rw [Algebra.intNorm_eq_norm,element_orbit d r hr]
  have mem (Q : Ideal (Cover d)) (v : Cover d) (h : v∈Q) : rot v∈turnIdeal d r hr Q :=
    Ideal.mem_map_of_mem (rotation d r hr.pow_eq_one).toRingHom h
  have h1 := mem _ _ hz
  have h2 := mem _ _ h1
  have h3 := mem _ _ h2
  have h4 := mem _ _ h3
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hz h1) h2) h3) h4

/-- Extended relative norm equals the product of the five ideal images,
including the ideals at ramified primes. -/
theorem ideal_orbit (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map ι=orbit (turnIdeal d r hr) I := by
  by_cases iz : I=⊥
  · simp [iz,orbit]
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have jn : J≠⊥ := by
    intro e
    rw [e,Ideal.mul_bot,Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let F (P : Ideal (Cover d)) := (Ideal.relNorm k[X] P).map ι
  let G := orbit (turnIdeal d r hr)
  have eq : F I*F J=G I*G J := by
    simp only [F,G,←Ideal.map_mul,←map_mul,←orbit_mul,←hJ,Ideal.relNorm_singleton,
      Ideal.map_span,Set.image_singleton,Algebra.intNorm_eq_norm,element_orbit d r hr,orbit_principal]
  have fj : F J≠⊥ := (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective k[X] (Cover d))).not.mpr
    ((Ideal.relNorm_eq_bot_iff (R:=k[X])).not.mpr jn)
  apply le_antisymm (norm_le_orbit d r hr I)
  change G I≤F I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right fj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I:=G I) (norm_le_orbit d r hr J)).trans eq.symm.le

omit [IsDedekindDomain (Cover d)] in
theorem ideal_period (I : Ideal (Cover d)) :
    let f := turnIdeal d r hr
    f (f (f (f (f I))))=I := by
  let e := (rotation d r hr.pow_eq_one).toRingHom
  change (((((I.map e).map e).map e).map e).map e)=I
  simp only [Ideal.map_map]
  have pow : e.comp (e.comp (e.comp (e.comp e)))=RingHom.id _ := by
    apply RingHom.ext
    intro z
    change (rot^5) z=z
    rw [order_five d r hr]
    rfl
  simp only [pow,Ideal.map_id]

end CoverNorm

section Cyclic
variable {A : Type*} [CommSemiring A]

/-- Clearing the denominators of the five cyclic partial products gives
a witness using addition and multiplication of integral ideals alone. -/
def mixed (f : A →+* A) (u v : A) :=
  orbit f v+
  u*f v*f (f v)*f (f (f v))*f (f (f (f v)))+
  u*f u*f (f v)*f (f (f v))*f (f (f (f v)))+
  u*f u*f (f u)*f (f (f v))*f (f (f (f v)))+
  u*f u*f (f u)*f (f (f u))*f (f (f (f v)))

theorem mixed_identity (f : A →+* A) (u v : A) (h : orbit f u=orbit f v)
    (period : f (f (f (f (f v))))=v) :
    u*f (mixed f u v)=v*mixed f u v := by
  let rest :=
    u*f v*f (f v)*f (f (f v))*f (f (f (f v)))+
    u*f u*f (f v)*f (f (f v))*f (f (f (f v)))+
    u*f u*f (f u)*f (f (f v))*f (f (f (f v)))+
    u*f u*f (f u)*f (f (f u))*f (f (f (f v)))
  calc
    _=v*orbit f u+v*rest := by simp only [mixed,orbit,rest,map_add,map_mul,period]; ring
    _=_ := by rw [h]; simp only [mixed,rest]; ring

end Cyclic

section Lift
variable {k : Type*} [Field k] (d r : k) (hr : IsPrimitiveRoot r 5)
  [IsDedekindDomain (Cover d)]
local notation "ι" => algebraMap k[X] (Cover d)
local instance : Module.Free k[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance : Module.Finite k[X] (Cover d) := (basis d).finite

theorem norm_lift (I : (Ideal (Cover d))⁰) (a b : Cover d) (an : a≠0) (bn : b≠0)
    (eq : Ideal.relNorm k[X] (I:Ideal (Cover d))*Ideal.span {Algebra.norm k[X] b}=
      Ideal.span {Algebra.norm k[X] a}) :
    ∃ Q : ClassGroup (Cover d), Q/rotateClass r hr.pow_eq_one Q=ClassGroup.mk0 I := by
  let f := turnIdeal d r hr
  let U := (I:Ideal (Cover d))*Ideal.span {b}
  let V := Ideal.span {a}
  have orb : orbit f U=orbit f V := by
    change orbit f ((I:Ideal (Cover d))*Ideal.span {b})=orbit f (Ideal.span {a})
    rw [orbit_mul,←ideal_orbit,orbit_principal,orbit_principal,
      ←element_orbit d r hr,←element_orbit d r hr]
    have he := congrArg (Ideal.map ι) eq
    simpa only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] using he
  let J := mixed f U V
  have jn : J≠⊥ := by
    intro h
    have le : orbit f V≤J :=
      le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left) le_sup_left
    have zv := le_antisymm (h ▸ le) bot_le
    change orbit f (Ideal.span {a})=⊥ at zv
    rw [orbit_principal,←element_orbit d r hr,Ideal.span_singleton_eq_bot] at zv
    exact (Algebra.norm_ne_zero_iff.mpr an)
      ((FaithfulSMul.algebraMap_injective k[X] (Cover d)) (zv.trans (map_zero ι).symm))
  let JJ : (Ideal (Cover d))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero jn⟩
  let aa := ElevenKummerHom.principalIdeal a an
  let bb := ElevenKummerHom.principalIdeal b bn
  let fJ : (Ideal (Cover d))⁰ := ⟨f J,mem_nonZeroDivisors_of_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective (rotation d r hr.pow_eq_one).injective).not.mpr jn)⟩
  have ideals : I*bb*fJ=aa*JJ := Subtype.ext (mixed_identity f U V orb (ideal_period d r hr V))
  have pr (z : Cover d) (nz : z≠0) : ClassGroup.mk0 (ElevenKummerHom.principalIdeal z nz)=1 :=
    (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨z,rfl⟩⟩
  have cl := congrArg ClassGroup.mk0 ideals
  simp only [map_mul,aa,bb,pr,one_mul,mul_one] at cl
  refine ⟨ClassGroup.mk0 JJ,?_⟩
  rw [div_eq_iff_eq_mul,rotateClass,ClassGroup.map_mk0 (rotation d r hr.pow_eq_one).toRingHom (rotation d r hr.pow_eq_one).injective JJ]
  exact cl.symm

theorem class_period (P : ClassGroup (Cover d)) :
    let f := rotateClass (d:=d) r hr.pow_eq_one
    f (f (f (f (f P))))=P := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  let f := rotateClass (d:=d) r hr.pow_eq_one
  let t := turnIdeal d r hr
  let T (H : (Ideal (Cover d))⁰) : (Ideal (Cover d))⁰ := ⟨t H.val,mem_nonZeroDivisors_of_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective (rotation d r hr.pow_eq_one).injective).not.mpr
      (nonZeroDivisors.coe_ne_zero H))⟩
  have step (H : (Ideal (Cover d))⁰) : f (ClassGroup.mk0 H)=ClassGroup.mk0 (T H) :=
    ClassGroup.map_mk0 _ (rotation d r hr.pow_eq_one).injective H
  change f (f (f (f (f (ClassGroup.mk0 I)))))=_
  rw [step,step,step,step,step]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact ideal_period d r hr _

end Lift

section Global
open SeventeenOcticJacobian SeventeenConductorSupport SeventeenReducedCharacter SeventeenKummerEvaluation ElevenAffineRing

private theorem primitive_global : IsPrimitiveRoot globalRoot 5 :=
  IsPrimitiveRoot.of_map_of_injective (f:=baseMap) (globalRoot_map ▸ SeventeenLocalBranchField.root_primitive)
    baseMap.injective

private theorem global_nonzero : globalD≠0 := fun e => global_no_square 0 (by simp [e])
local instance : IsDedekindDomain (Curve globalD) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr global_nonzero)

local instance : Module.Free globalBase[X] (Cover globalD) := Module.Free.of_basis (basis globalD).basis
local instance : Module.Finite globalBase[X] (Cover globalD) := (basis globalD).finite

/-- The remaining function-norm problem is quantified over reduced divisors
of degree at most two. The equality of principal ideals permits the constant
arising from normalization of the monic ordinate norm generator. -/
def FunctionNorm : Prop :=
  ∀ (u v : globalBase[X]), u.Monic → u.natDegree≤2 → v.degree<u.degree →
    u∣branchPolynomial (-globalD)-v^2 →
    (∃ w : E,w^5=value (u.map globalBase.subtype) (v.map globalBase.subtype) (branch .oddRamified)) →
    ∃ a b : Cover globalD, a≠0 ∧ b≠0 ∧
      Ideal.relNorm globalBase[X] (graph globalD u v)*Ideal.span {Algebra.norm globalBase[X] b}=
        Ideal.span {Algebra.norm globalBase[X] a}

theorem global_lift (fields : FunctionNorm) (P : GlobalGroup)
    (triv : SeventeenCurveDescent.globalCharacter P.toMul=1) :
    ∃ Q : GlobalGroup,Q-globalRotate Q=P := by
  let e := ClassGroup.mulEquiv (curveEquiv globalD).symm
  obtain ⟨u,v,mon,deg,sm,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P.toMul)
  have pp : P.toMul=SeventeenRotationKernel.pairClass globalD u v := e.symm_apply_eq.mp rep
  have c : u∣branchPolynomial (-globalD)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cn := constant_ne_zero global_no_square (by simpa [branchPolynomial] using c)
  obtain ⟨a,ha,ev⟩ := character_pair (branch .oddRamified) (d:=globalD) rfl global_nonzero u v mon c cn
  have one : QuotientGroup.mk' (fifthPowers E) a=1 := ev.symm.trans (pp ▸ triv)
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp one
  have fifth : (w:E)^5=value (u.map globalBase.subtype) (v.map globalBase.subtype) (branch .oddRamified) :=
    (congrArg Units.val hw).trans ha
  obtain ⟨n,b,nn,bn,hN⟩ := fields u v mon deg sm c ⟨w,fifth⟩
  obtain ⟨Q,hQ⟩ := norm_lift globalD globalRoot primitive_global (graphIdeal globalD u v) n b nn bn hN
  let r := (rotateClass (d:=globalD) globalRoot globalRoot_fifth).toAdditive
  let q := Additive.ofMul Q
  have represent : SeventeenRotationKernel.pairClass globalD u v=ClassGroup.mk0 (graphIdeal globalD u v) :=
    ClassGroup.mulEquiv_mk0 _ _
  have diff : q-r q=P := Additive.toMul.injective (hQ.trans (represent.symm.trans pp.symm))
  have fifthRot : r (r (r (r (r q))))=q := class_period globalD globalRoot primitive_global Q
  refine ⟨-(r q),?_⟩
  change -(r q)-r (r (r (r (-(r q)))))=P
  simp only [map_neg,fifthRot]
  rw [←diff]; abel

theorem ramified_odd_excluded {W : Type*} {oct : TopologicalSpace OcticGroup}
    [@CompactSpace OcticGroup oct] [AddCommGroup W] [TopologicalSpace W] [T2Space W]
    (fields : FunctionNorm) (logarithm : LogarithmInput W oct)
    (hs : SeventeenStickelberger.StickelbergerRelation) (hr : SeventeenStickelberger.RealNormRelation)
    {a b c : ℤ} (nonzero : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (h17 : (17:ℤ)∣a+b) (odd : ¬(2:ℤ)∣a*b) : a^17+b^17≠c^5 :=
  SeventeenReducedCharacter.ramified_odd_excluded (global_lift fields) logarithm hs hr nonzero prim h17 odd

end Global
end
end Proofs.Beal.SeventeenCyclicIdealLift
