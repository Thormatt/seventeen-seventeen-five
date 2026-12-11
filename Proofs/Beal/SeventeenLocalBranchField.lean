module

public import Proofs.Beal.SeventeenLocalCurveCharacter
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.ComputeDegree

/-! # The branch field for the ramified conductor-17 disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalBranchField

open NumberField Polynomial SeventeenTraceField SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenSampleCharacter SeventeenLocalFifthRoot SeventeenLocalCurveCharacter

noncomputable section
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev c17 := IsCMField.ringOfIntegersComplexConj C17
private abbrev proj (n : ℕ) := Ideal.Quotient.mk (p^n)

private def atLevel (n : ℕ) : O17 ⧸ p^n →+* O17 ⧸ p^n :=
  Ideal.Quotient.lift _ ((proj n).comp c17.toRingEquiv.toRingHom) (by
    intro a ha
    change proj n (c17 a)=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a ∈ (Ideal.span {(5:O17)})^n at ha
    change c17 a ∈ (Ideal.span {(5:O17)})^n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha ⊢
    simpa only [map_pow,map_ofNat] using map_dvd c17 ha)

private theorem level_mk (n : ℕ) (a : O17) : atLevel n (proj n a)=proj n (c17 a) :=
  Ideal.Quotient.lift_mk ..

private theorem commute {m n : ℕ} (h : m≤n) :
    (Ideal.Quotient.factorPow p h).comp ((atLevel n).comp (AdicCompletion.evalₐ p n).toRingHom)=
    (atLevel m).comp (AdicCompletion.evalₐ p m).toRingHom := by
  ext x
  obtain ⟨c,rfl⟩ := AdicCompletion.mk_surjective p O17 x
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,AdicCompletion.evalₐ_mk]
  rw [level_mk,level_mk]
  change proj m (c17 (c n))=proj m (c17 (c m))
  have e := AdicCompletion.AdicCauchySequence.mk_eq_mk h c
  rw [smul_eq_mul,Ideal.mul_top] at e
  exact congrArg (atLevel m) e

private def completed : A →+* A :=
  AdicCompletion.liftRingHom p (fun n => (atLevel n).comp (AdicCompletion.evalₐ p n).toRingHom)
    (by intro m n h; exact commute h)

private theorem eval_completed (a : A) (n : ℕ) :
    AdicCompletion.evalₐ p n (completed a)=atLevel n (AdicCompletion.evalₐ p n a) := by
  unfold completed
  rw [AdicCompletion.evalₐ_liftRingHom]
  rfl

private theorem twice_completed (a : A) : completed (completed a)=a := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_completed,eval_completed]
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ p n) a)
  rw [←hr,level_mk,level_mk]
  apply congrArg (proj n)
  apply RingOfIntegers.ext
  exact IsCMField.complexConj_apply_apply C17 _

private def integralConj : A ≃+* A :=
  RingEquiv.ofRingHom completed completed (RingHom.ext twice_completed) (RingHom.ext twice_completed)

private theorem integral_on_base (x : R) : integralConj (inclusion x)=inclusion x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ p n (completed (inclusion x))=_
  rw [eval_completed,inclusion,AdicCompletion.evalₐ_liftRingHom]
  change atLevel n (level n (AdicCompletion.evalₐ five n x))=level n (AdicCompletion.evalₐ five n x)
  obtain ⟨a,e⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ five n) x)
  rw [←e,level,Ideal.Quotient.lift_mk]
  exact (level_mk n _).trans (congrArg (proj n) (c17.commutes a))
  case hf => intro m n h; exact compatible h

private theorem integral_on_int (a : O17) :
    integralConj (algebraMap O17 A a)=algebraMap O17 A (c17 a) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ p n (completed (AdicCompletion.of p O17 a))=
    AdicCompletion.evalₐ p n (AdicCompletion.of p O17 (c17 a))
  rw [eval_completed,AdicCompletion.evalₐ_of,AdicCompletion.evalₐ_of,level_mk]

private theorem inverse_root : integralConj z17*z17=1 := by
  rw [z17,integral_on_int,←map_mul]
  rw [←map_one (algebraMap O17 A)]
  apply congrArg (algebraMap O17 A)
  apply RingOfIntegers.ext
  change IsCMField.complexConj C17 zeta*zeta=1
  let f : C17 →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply f.injective
  rw [map_mul,IsCMField.complexEmbedding_complexConj,map_one]
  have hz : (f zeta)^17=1 := by rw [←map_pow,primitive.pow_eq_one,map_one]
  rw [←Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz (by decide))]
  exact inv_mul_cancel₀ ((map_ne_zero f).mpr (primitive.ne_zero (by decide)))

private theorem integral_on_branch : integralConj B= -B := by
  have h := congrArg integralConj branch_identity
  simp only [map_sub,map_one,map_mul,map_ofNat,map_pow,map_add] at h
  apply one_minus_unit.mul_left_cancel
  linear_combination (norm := ring) -z17*h + branch_identity -
    (16*17^4+integralConj B)*inverse_root

private theorem branch_ne_zero : B≠0 := by
  intro zero
  have h := branch_identity
  rw [zero,mul_zero] at h
  have eq : z17= -1 := by
    have sum := (mul_eq_zero.mp h.symm).resolve_left (by norm_num : (16*17^4:A)≠0)
    linear_combination sum
  have pow : z17^17=1 := by
    change (algebraMap O17 A rootInt)^17=1
    rw [←map_pow,primitive.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
  rw [eq] at pow
  norm_num at pow

private def fieldConj : H ≃+* H := IsFractionRing.ringEquivOfRingEquiv integralConj

private abbrev maximal : Ideal A := Ideal.span {(5:A)}
private theorem prime_five : Prime (5:A) := by
  have he : p.map (algebraMap O17 A)=maximal := by
    change (Ideal.span {(5:O17)}).map _=_
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have hm : maximal.IsMaximal := he ▸ AdicCompletion.isMaximal_map_of_le p p le_rfl p.fg_of_isNoetherianRing
  exact (Ideal.span_singleton_prime (by norm_num)).mp hm.isPrime

private def shifted : A[X] := X^4+C 5*X^3+C 10*X^2+C 10*X+C 5

private theorem shifted_irr : Irreducible shifted := by
  have mon : shifted.Monic := by unfold shifted; monicity <;> decide
  have deg : shifted.degree=4 := by unfold shifted; compute_degree <;> norm_num
  obtain ⟨_,hunit,_⟩ := prime_five
  apply irreducible_of_eisenstein_criterion (P:=maximal)
    ((Ideal.span_singleton_prime (by norm_num)).mpr prime_five)
  · rw [mon,Ideal.mem_span_singleton]
    exact fun h => hunit (isUnit_of_dvd_one h)
  · intro n hn
    rw [deg] at hn
    have lt : n<4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]
    all_goals exact ⟨2,by norm_num⟩
  · rw [deg]; decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [shifted,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C_zero]
    norm_num
    intro e
    obtain ⟨c,hc⟩ := e
    apply hunit
    apply isUnit_of_dvd_one
    exact ⟨c,mul_left_cancel₀ (by norm_num : (5:A)≠0) (by linear_combination hc)⟩
  · exact mon.isPrimitive

/-- The fifth cyclotomic polynomial stays irreducible even over the larger
unramified conductor-17 local field. -/
theorem cyclotomic_irreducible : Irreducible (cyclotomic 5 H) := by
  rw [←map_cyclotomic 5 (algebraMap A H)]
  apply ((cyclotomic.monic 5 A).irreducible_iff_irreducible_map_fraction_map (K:=H)).mp
  apply (MulEquiv.irreducible_iff (taylorEquiv (1:A))).mp
  have eq : taylorEquiv (1:A) (cyclotomic 5 A)=shifted := by
    rw [cyclotomic_prime]
    have tx : taylorEquiv (1:A) X=X+C 1 := taylor_X 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_pow,tx]
    unfold shifted
    simp only [map_ofNat,map_one]
    norm_num
    ring
  rw [eq]
  exact shifted_irr

local instance : IsCyclotomicExtension {5} H U := CyclotomicField.isCyclotomicExtension 5 H
def xi : U := IsCyclotomicExtension.zeta 5 H U
theorem xi_primitive : IsPrimitiveRoot xi 5 := IsCyclotomicExtension.zeta_spec 5 H U

private abbrev phi := cyclotomic 5 H
private abbrev basis := xi_primitive.powerBasis H

private theorem minpoly_gen : minpoly H basis.gen=phi := by
  rw [IsPrimitiveRoot.powerBasis_gen]
  exact (xi_primitive.minpoly_eq_cyclotomic_of_irreducible cyclotomic_irreducible).symm

private def presentation : AdjoinRoot phi ≃ₐ[H] U :=
  AdjoinRoot.equiv' phi basis (by rw [minpoly_gen,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    (by rw [←minpoly_gen]; exact minpoly.aeval _ _)

private theorem presentation_root : presentation (AdjoinRoot.root phi)=xi := by
  change AdjoinRoot.liftAlgHom phi (Algebra.ofId H U) basis.gen (by rw [←minpoly_gen]; exact minpoly.aeval _ _) (AdjoinRoot.root phi)=xi
  rw [AdjoinRoot.liftAlgHom_root,IsPrimitiveRoot.powerBasis_gen]

private def extensionConj : U ≃+* U :=
  let e := AdjoinRoot.mapRingEquiv fieldConj phi phi (by rw [map_cyclotomic])
  presentation.symm.toRingEquiv.trans (e.trans presentation.toRingEquiv)

private theorem extends_conj (x : H) :
    extensionConj (algebraMap H U x)=algebraMap H U (fieldConj x) := by
  change presentation (AdjoinRoot.map fieldConj phi phi (by rw [map_cyclotomic]) (presentation.symm (algebraMap H U x)))=_
  rw [presentation.symm.commutes]
  change presentation (AdjoinRoot.map fieldConj phi phi (by rw [map_cyclotomic]) (AdjoinRoot.of phi x))=_
  rw [AdjoinRoot.map_of]
  exact presentation.commutes (fieldConj x)

private theorem fixes_xi : extensionConj xi=xi := by
  change presentation (AdjoinRoot.map fieldConj phi phi (by rw [map_cyclotomic]) (presentation.symm xi))=_
  rw [←presentation_root,presentation.symm_apply_apply,AdjoinRoot.map_root]

private theorem conjugate_toField (a : A) :
    extensionConj (toField a)=toField (integralConj a) := by
  change extensionConj (algebraMap H U (algebraMap A H a))=_
  rw [extends_conj,fieldConj,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

private theorem twice_field (x : H) : fieldConj (fieldConj x)=x := by
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  simp only [IsFractionRing.mk'_eq_div,map_div₀,fieldConj,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap A H (completed (completed a))/algebraMap A H (completed (completed (b:A)))=_
  rw [twice_completed,twice_completed]

private theorem twice_extension (x : U) : extensionConj (extensionConj x)=x := by
  let f : U →ₐ[H] U :=
    { extensionConj.toRingHom.comp extensionConj.toRingHom with
      commutes' := fun r => by change extensionConj (extensionConj (algebraMap H U r))=_
                               rw [extends_conj,extends_conj,twice_field] }
  have e : f=AlgHom.id H U := basis.algHom_ext (by
    rw [IsPrimitiveRoot.powerBasis_gen]
    change extensionConj (extensionConj xi)=xi
    rw [fixes_xi,fixes_xi])
  exact DFunLike.congr_fun e x

/-- The field generated by the actual octic completion and a primitive fifth
root of unity, inside the field used by the local descent character. -/
def small : Subfield U := Subfield.closure (Set.range diskMap ∪ {xi})

/-- An involution fixing this field exchanges the two branch points. -/
theorem branch_conjugation : ∃ j : U ≃+* U, Function.Involutive j ∧
    (∀ x ∈ small, j x=x) ∧ j (toField B)= -toField B ∧ toField B≠0 := by
  refine ⟨extensionConj,twice_extension,?_,?_,?_⟩
  · have sub : small ≤ extensionConj.toRingHom.eqLocusField (RingHom.id U) := by
      apply Subfield.closure_le.mpr
      rintro x (⟨a,rfl⟩ | e)
      · change extensionConj (toField (inclusion a))=toField (inclusion a)
        rw [conjugate_toField,integral_on_base]
      · obtain rfl := Set.mem_singleton_iff.mp e
        exact fixes_xi
    exact fun _ h => sub h
  · rw [conjugate_toField,integral_on_branch,map_neg]
  · exact fun h => branch_ne_zero (((algebraMap H U).injective.comp (IsFractionRing.injective A H))
      (h.trans (map_zero toField).symm))

theorem nonsquare : ¬∃ b : small, (b:U)^2=diskMap (curveConstant five) := by
  obtain ⟨j,_,fix,flip,nz⟩ := branch_conjugation
  have sq : toField B^2=diskMap (curveConstant five) := by rw [←map_pow,branch_square]; rfl
  have out : toField B ∉ small := by
    intro mem
    have e := (fix _ mem).symm.trans flip
    exact nz (by linear_combination e/2)
  rintro ⟨b,h⟩
  obtain e|e := sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans sq.symm)
  · exact out (e ▸ b.property)
  · exact out ((small.neg_mem_iff).mp (e ▸ b.property))

def d : small :=
  ⟨diskMap (curveConstant five), Subfield.subset_closure (Or.inl ⟨_,rfl⟩)⟩
def root : small := ⟨xi,Subfield.subset_closure (Or.inr rfl)⟩
theorem root_primitive : IsPrimitiveRoot root 5 :=
  IsPrimitiveRoot.of_map_of_injective (f:=small.subtype) xi_primitive small.subtype_injective

theorem no_branch (y : small) : y^2≠d := fun h => nonsquare ⟨y,congrArg Subtype.val h⟩

/-- A rotation-fixed monic Mumford polynomial of degree at most two is 1.
A fixed positive degree would force its constant coefficient to vanish. -/
theorem fixed_mumford {u v : small[X]} (mon : u.Monic) (deg : u.natDegree≤2)
    (curve : u ∣ X^5+C d-v^2)
    (rot : u.comp (C root*X)=C (root^u.natDegree)*u) : u=1 := by
  by_cases hz : u.natDegree=0
  · exact mon.natDegree_eq_zero.mp hz
  have nontriv : root^u.natDegree≠1 := by
    intro h
    have h5 := root_primitive.dvd_of_pow_eq_one u.natDegree h
    omega
  have h := congrArg (eval 0) rot
  simp only [eval_comp,eval_mul,eval_C,eval_X,mul_zero] at h
  have hu : u.eval 0=0 := by
    apply (mul_eq_zero.mp (show (root^u.natDegree-1)*u.eval 0=0 by linear_combination -h)).resolve_left
    exact sub_ne_zero.mpr nontriv
  obtain ⟨w,hw⟩ := curve
  have he := congrArg (eval 0) hw
  simp only [eval_sub,eval_add,eval_pow,eval_X,zero_pow (by decide : 5≠0),zero_add,eval_C,
    eval_mul,hu,zero_mul,sub_eq_zero] at he
  exact (no_branch (v.eval 0) he.symm).elim

/-- The rotated monic abscissa of a reduced divisor, with multiplicities. -/
def rotatedU (u : small[X]) : small[X] :=
  C (root^u.natDegree)*u.comp (C root⁻¹*X)

theorem rotation_scaling (u : small[X]) :
    (rotatedU u).comp (C root*X)=C (root^u.natDegree)*u := by
  have r0 := root_primitive.ne_zero (by decide : 5≠0)
  simp only [rotatedU,mul_comp,C_comp,comp_assoc,X_comp,←mul_assoc,←map_mul,
    inv_mul_cancel₀ r0,map_one,one_mul,comp_X]

/-- The horizontal fiber has exactly the five rotated abscissas counted with
multiplicity. The formula includes a repeated ramification point at x = 0. -/
theorem orbit_fiber {L : Type*} [Field L] [Algebra small L] {x y : L}
    (curve : y^2=x^5+algebraMap small L d) :
    X^5+C (algebraMap small L d)-C (y^2) =
      ∏ i ∈ Finset.range 5, (X-C ((algebraMap small L root)^i*x)) := by
  have e : X^5+C (algebraMap small L d)-C (y^2)=(X^5-C (x^5) : L[X]) := by
    rw [curve,map_add]
    ring
  rw [e]
  exact X_pow_sub_C_eq_prod (root_primitive.map_of_injective (algebraMap small L).injective)
    (by decide) rfl

/-- The reduced Mumford representation and the rotation induced by X ↦ ξX
over the field containing ξ. The last equality is the principal-divisor
relation from each fiber of the Y-coordinate. -/
structure MumfordRotation (J : Type*) [AddCommGroup J] where
  u : J → small[X]
  v : J → small[X]
  rotate : J →+ J
  monic (P) : (u P).Monic
  degree (P) : (u P).natDegree ≤ 2
  onCurve (P) : u P ∣ X^5+C d-(v P)^2
  identity (P) : u P=1 → P=0
  rotate_u (P) : u (rotate P)=rotatedU (u P)
  orbitSum (P) : P+rotate P+rotate (rotate P)+rotate (rotate (rotate P))+
    rotate (rotate (rotate (rotate P)))=0

variable {J : Type*} [AddCommGroup J]

/-- The endomorphism 1−ξ has trivial rational kernel in this representation. -/
theorem rotation_injective (M : MumfordRotation J) :
    Function.Injective (fun x => x-M.rotate x) := by
  intro x y h
  have fixed : M.rotate (x-y)=x-y := by
    apply Eq.symm
    apply sub_eq_zero.mp
    calc
      _ = (x-M.rotate x)-(y-M.rotate y) := by rw [map_sub]; abel
      _ = 0 := sub_eq_zero.mpr h
  have r := rotation_scaling (M.u (x-y))
  rw [←M.rotate_u,fixed] at r
  exact sub_eq_zero.mp (M.identity _ (fixed_mumford (M.monic _) (M.degree _) (M.onCurve _) r))

/-- The degree-four cyclotomic relation and injectivity of 1−ξ imply
injectivity of multiplication by five. This asserts uniqueness of division. -/
theorem five_injective (M : MumfordRotation J) : Function.Injective (fun x : J => (5:ℕ) • x) := by
  let f (x : J) := x-M.rotate x
  have cancel (x : J) (h : f x=0) : x=0 := rotation_injective M (by simpa [f] using h)
  intro x y h
  let z := x-y
  have hz : (5:ℕ) • z=0 := by simp only [z,nsmul_sub,h,sub_self]
  have pass (a : J) (ha : (5:ℕ) • a=0) : (5:ℕ) • M.rotate a=0 := by rw [←map_nsmul,ha,map_zero]
  have h1 := pass z hz
  have h2 := pass _ h1
  have h3 := pass _ h2
  have h4 : f (f (f (f z)))=0 := by
    simp only [f,map_sub]
    linear_combination (norm := abel) M.orbitSum z-h1+h2-h3
  exact sub_eq_zero.mp (cancel _ (cancel _ (cancel _ (cancel _ h4))))

/-- In particular uniqueness restricts to a smaller group that embeds here,
even if rotation itself is only defined after adjoining ξ. -/
theorem five_injective_on_base {L : Type*} [AddCommGroup L] (M : MumfordRotation J)
    (embedding : L →+ J) (faithful : Function.Injective embedding) :
    Function.Injective (fun x : L => (5:ℕ) • x) := by
  intro x y e
  apply faithful
  apply five_injective M
  simpa only [map_nsmul] using congrArg embedding e

end
end Proofs.Beal.SeventeenLocalBranchField
