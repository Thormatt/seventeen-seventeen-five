module

public import Proofs.Beal.SeventeenRamifiedGlobalStep

/-! # The conductor-85 class-group input to the exponent-17 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenClassCriterion

open SeventeenConductorSupport SeventeenDescentIdeal SeventeenStickelberger SeventeenKummerEvaluation
open SeventeenConductorUnits SeventeenUnitDetection SeventeenRamifiedGlobalStep
open FractionalIdeal Polynomial NumberField
open scoped nonZeroDivisors
noncomputable section

/-- Every fifth-torsion ideal class inverted by the automorphism ζ ↦ ζ¹⁶ is trivial.
Both hypotheses concern classes, so the representative need not itself be inverted. -/
def NoInvertedFiveTorsion : Prop :=
  ∀ I : FIˣ, ClassGroup.mk E I ^ 5 = 1 →
    ClassGroup.mk E (onUnitIdeal exponent I) = (ClassGroup.mk E I)⁻¹ → ClassGroup.mk E I = 1

private theorem comp_ideal (a b : G) (I : FIˣ) :
    onUnitIdeal (a*b) I=onUnitIdeal a (onUnitIdeal b I) := by
  have comp : sigmaO (a*b)=(sigmaO b).trans (sigmaO a) := by
    ext v
    change sigma (a*b) _=sigma a (sigma b _)
    rw [sigma,map_mul]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO (a*b)) _=_
  rw [comp,ringEquivOfRingEquiv_trans_apply E E E]
  rfl

private theorem one_ideal (I : FIˣ) : onUnitIdeal 1 I=I := by
  have one : sigmaO 1=RingEquiv.refl O := by
    ext v
    change sigma 1 _=_
    rw [sigma,map_one]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv E E (sigmaO 1) _=_
  rw [one,ringEquivOfRingEquiv_refl]
  rfl

/-- Principality is preserved by the induced automorphism of fractional ideals. -/
private theorem map_trivial (a : G) {I : FIˣ} (hi : ClassGroup.mk E I=1) :
    ClassGroup.mk E (onUnitIdeal a I)=1 := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at hi ⊢
  obtain ⟨x,hx⟩ := hi
  use IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (sigmaO a) x
  change ringEquivOfRingEquiv E E (sigmaO a) (I:FI)=_
  rw [hx,ringEquivOfRingEquiv_spanSingleton]

/-- On the simultaneous minus part for complex conjugation and j, the
single Stickelberger relation already kills every class of order dividing five. -/
theorem minus_trivial (hs : StickelbergerRelation) (I : FIˣ) (hf : ClassGroup.mk E I^5=1)
    (hc : ClassGroup.mk E (onUnitIdeal conjExponent I)=(ClassGroup.mk E I)⁻¹)
    (hj : ClassGroup.mk E (onUnitIdeal exponent I)=(ClassGroup.mk E I)⁻¹) :
    ClassGroup.mk E I=1 := by
  let f (a:G) := ClassGroup.mk E (onUnitIdeal a I)
  rw [←one_ideal I]
  apply orbit_test f
  · intro a
    change (ClassGroup.mk E (onUnitIdeal a I))^5=1
    rw [←map_pow,←map_pow]
    exact map_trivial a (I:=I^5) (by rw [map_pow,hf])
  · simpa only [f,one_ideal] using hc
  · intro a
    have h : ClassGroup.mk E (onUnitIdeal exponent I*I)=1 := by rw [map_mul,hj,inv_mul_cancel]
    have e := map_trivial a h
    rw [map_mul,map_mul] at e
    exact (mul_eq_one_iff_eq_inv).mp (by simpa only [f,comp_ideal] using e)
  · intro a
    simpa only [f,mul_comm a,comp_ideal] using hs (onUnitIdeal a I)

/-- The two classical relations imply the single arithmetic input of the
endpoint, including when inversion holds only in the class group. -/
theorem of_classical_relations (hs : StickelbergerRelation) (hr : RealNormRelation) :
    NoInvertedFiveTorsion := fun I hf hj => minus_trivial hs I hf (hr I) hj

/-- A finite class group with no simultaneous minus fifth torsion has no
cyclic quintic quotient on which both involutions act by negation. -/
theorem minus_quotient {M : Type*} [AddCommGroup M] [Finite M] (c j : M →+ M)
    (cc : Function.Involutive c) (jj : Function.Involutive j) (cj : Function.Commute c j)
    (vanish : ∀ z : M, (5:ℕ) • z=0 → c z= -z → j z= -z → z=0)
    (χ : M →+ ZMod 5) (χc : ∀ z, χ (c z)= -χ z) (χj : ∀ z, χ (j z)= -χ z)
    (x : M) : χ x=0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let z := x-c x-j x+c (j x)
  have cm : c z= -z := by simp only [z,map_add,map_sub,cc x,cc (j x)]; abel
  have jm : j z= -z := by
    simp only [z,map_add,map_sub,←cj.eq,jj x]
    abel
  let n := addOrderOf z
  have ann : n • z=0 := addOrderOf_nsmul_eq_zero _
  have prime : ¬5∣n := by
    rintro ⟨k,hk⟩
    have killed : (5:ℕ) • (k • z)=0 := by rw [←mul_smul,←hk]; exact ann
    have zero := vanish (k • z) killed (by rw [map_nsmul,cm,smul_neg])
      (by rw [map_nsmul,jm,smul_neg])
    have small := Nat.le_of_dvd (show 0<k by have := addOrderOf_pos z; change 0<n at this; omega)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero)
    change n≤k at small
    have pos : 0<n := addOrderOf_pos _
    omega
  have chi0 : χ z=0 := by
    have eq := congrArg χ ann
    rw [map_nsmul,map_zero,nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (fun hh => prime ((ZMod.natCast_eq_zero_iff ..).mp hh))
  have mul : (4:ZMod 5)*χ x = 0 := by
    simp only [z,map_sub,map_add,χc,χj] at chi0
    linear_combination chi0
  exact (mul_eq_zero.mp mul).resolve_left (by decide)

private theorem signed_unit (classes : NoInvertedFiveTorsion)
    (t : Twist) {u v : E[X]} (mon : u.Monic) (deg : u.natDegree≤2)
    (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (curve : u ∣ X^5+C ((branch t)^2)-v^2) :
    ∃ (η : U) (w : E), η∈negativeUnits ∧ value u v (branch t)/value u v (-branch t)=(η:O) • w^5 := by
  let x := value u v (branch t)/value u v (-branch t)
  have anti := conjugate_ratio t ju jv
  apply negative_representative anti
  obtain ⟨J,hJ,_⟩ := descent_ideal t mon deg ju jv curve
  change J^5=spanSingleton O⁰ x at hJ
  by_cases hj : J=0
  · have hx : x=0 := by simpa [hj] using hJ.symm
    exact ⟨1,0,by simpa [x] using hx⟩
  let I : FIˣ := Units.mk0 J hj
  have hI : (I:FI)^5=spanSingleton O⁰ x := hJ
  have hi : onUnitIdeal exponent I=I⁻¹ := Units.ext (root_anti_invariant anti hI)
  exact (root_class hI).2.mp (classes I (root_class hI).1 (by rw [hi,map_inv]))

private theorem class_mem (classes : NoInvertedFiveTorsion)
    (t : Twist) {u v : E[X]} (mon : u.Monic) (deg : u.natDegree≤2)
    (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (curve : u ∣ X^5+C ((branch t)^2)-v^2) (a : Eˣ) (ha : (a:E)=value u v (branch t)) :
    globalClass a∈unitClasses := by
  let b := value u v (-branch t)
  let c := (-1:E)^u.natDegree*u.coeff 0
  have product : (a:E)*b=c^5 := ha ▸ product_eq_fifth mon (branch t) curve
  have cn : c≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (avoids_branch t jv curve)
  have bn : b≠0 := right_ne_zero_of_mul (product ▸ pow_ne_zero 5 cn)
  obtain ⟨η,w,hm,hr⟩ := signed_unit classes t mon deg ju jv curve
  rw [←ha,Algebra.smul_def] at hr
  change (a:E)/b=(toGlobalUnit η:Eˣ)*w^5 at hr
  have eq : (a:E)^2=(toGlobalUnit η:Eˣ)*(w*c)^5 := by
    rw [mul_pow,←mul_assoc,←hr,←product]
    field_simp
  have wn : w*c≠0 := fun h => (pow_ne_zero 2 a.ne_zero) (by simp [h] at eq)
  let v := Units.mk0 _ wn
  have units : a^2=toGlobalUnit η*v^5 := Units.ext eq
  have square : (globalClass a)^2=globalClass (toGlobalUnit η) := by
    rw [←map_pow,units,map_mul,show globalClass (v^5)=1 from (QuotientGroup.eq_one_iff _).mpr ⟨v,rfl⟩]
    exact _root_.mul_one (globalClass (toGlobalUnit η))
  have fifth : (globalClass a)^5=1 := by
    rw [←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  have mem : (globalClass a)^2∈unitClasses := square ▸ ⟨η,hm,rfl⟩
  have sixth := unitClasses.pow_mem mem 3
  rwa [←pow_mul,show 2*3=5+1 by decide,pow_succ,fifth,_root_.one_mul (globalClass a)] at sixth

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Restriction detects every geometric descent class under the single
conductor-85 class hypothesis. -/
theorem global_mem (g : DescentGeometry A B) (classes : NoInvertedFiveTorsion)
    (p : A) : (g.globalEval p).toMul∈unitClasses := by
  obtain ⟨u,v,a,mon,deg,ju,jv,cv,ha,ev⟩ := g.reduced p
  rw [ev]
  exact class_mem classes _ mon deg ju jv cv a ha

/-- Only two properties of the actual global image are used: local detection
of zero and the vanishing of the trace. The arithmetic can supply them separately. -/
theorem trace_zero_of_detection (g : DescentGeometry A B)
    (detect : ∀ p, g.localEval (g.loc p)=0 → g.globalEval p=0)
    (trace : ∀ p, traceClass (g.localEval (g.loc p))=0)
    (m : ℕ) (q : B) (global : (5^m:ℕ) • q∈Set.range g.loc) : traceClass (g.localEval q)=0 := by
  let r := g.rotation.rotate
  let f (x : B) := x-r x
  have lift (x : B) (hx : f x∈Set.range g.loc) : x∈Set.range g.loc := by
    obtain ⟨p,hp⟩ := hx
    obtain ⟨w,hw⟩ := g.global_exact p (detect p (hp ▸ g.local_kernel x))
    refine ⟨w,SeventeenLocalBranchField.rotation_injective g.rotation ?_⟩
    change g.loc w-r (g.loc w)=x-r x
    rw [show r (g.loc w)=g.loc (g.globalRotate w) from (g.rotate_commutes w).symm,←map_sub,hw,hp]
  have four (x : B) : f (f (f (f x)))= -r (5 • x)+r (r (5 • x))-r (r (r (5 • x))) := by
    simp only [f,map_sub,map_nsmul,r]
    linear_combination (norm := abel) g.rotation.orbitSum x
  have image : q∈Set.range g.loc := by
    induction m generalizing q with
    | zero => simpa only [pow_zero,one_smul] using global
    | succ m ih =>
      obtain ⟨p,hp⟩ := ih ((5:ℕ) • q) (by simpa only [pow_succ,mul_smul] using global)
      apply lift q
      apply lift (f q)
      apply lift (f (f q))
      apply lift (f (f (f q)))
      rw [four,←hp]
      use -g.globalRotate p+g.globalRotate (g.globalRotate p)-g.globalRotate (g.globalRotate (g.globalRotate p))
      simp only [map_sub,map_add,map_neg,g.rotate_commutes,r]
  obtain ⟨p,rfl⟩ := image
  exact trace p

/-- The class criterion places every global evaluation in the unit subgroup
where B241 proves detection and B242 proves trace vanishing. -/
theorem trace_zero (g : DescentGeometry A B) (classes : NoInvertedFiveTorsion)
    (m : ℕ) (q : B) (global : (5^m:ℕ) • q∈Set.range g.loc) : traceClass (g.localEval q)=0 := by
  let u (p : A) : Additive unitClasses := Additive.ofMul ⟨(g.globalEval p).toMul,global_mem g classes p⟩
  have eq (p : A) : g.localEval (g.loc p)=restrictClasses (u p) := g.eval_commutes p
  apply trace_zero_of_detection g _ _ m q global
  · intro p hz
    rw [eq] at hz
    have ue : u p=0 := restrictClasses_injective (hz.trans restrictClasses.map_zero.symm)
    exact congrArg (fun t : Additive unitClasses => Additive.ofMul t.toMul.val) ue
  · intro p
    rw [eq,trace_restricted]

end
end Proofs.Beal.SeventeenClassCriterion
