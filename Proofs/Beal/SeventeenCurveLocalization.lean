module

public import Proofs.Beal.SeventeenCurveDescent
public import Proofs.Beal.SeventeenReduction

/-! # Localization of the ramified exponent-seventeen curve and its character -/

@[expose] public section
namespace Proofs.Beal.SeventeenCurveLocalization

open Polynomial SeventeenCurveDescent
open scoped nonZeroDivisors
noncomputable section
variable {k l : Type*} [Field k] [Field l] (i : k →+* l) {d : k} {e : l} (h : i d=e)

def coverMap : Cover d →+* Cover e :=
  AdjoinRoot.map (mapRingHom i) _ _ (by simp [coverPoly,branchPoly,h])

theorem map_x : coverMap i h (x d)=x e := AdjoinRoot.map_root ..
theorem map_base (p : k[X]) :
    coverMap i h (algebraMap k[X] _ p)=algebraMap l[X] _ (p.map i) := AdjoinRoot.map_of ..

def fiveBasis (d : k) : Module.Basis (Fin 5) k[X] (Cover d) :=
  (basis d).basis.reindex (finCongr (cover_degree d))

theorem basis_val (d : k) (j : Fin 5) : fiveBasis d j=x d^j.val := by
  rw [fiveBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

theorem map_basis (j : Fin 5) : coverMap i h (fiveBasis d j)=fiveBasis e j := by
  rw [basis_val,basis_val,map_pow,map_x]

theorem map_repr (z : Cover d) (j : Fin 5) :
    (fiveBasis e).repr (coverMap i h z) j=((fiveBasis d).repr z j).map i := by
  have expand : coverMap i h z=∑ b, (((fiveBasis d).repr z b).map i) • fiveBasis e b := by
    conv_lhs => rw [←(fiveBasis d).sum_repr z]
    simp only [map_sum,Algebra.smul_def,map_mul,map_base,map_basis]
  rw [expand]
  classical
  simp [Module.Basis.repr_self,Finsupp.single_apply]

theorem coverMap_injective : Function.Injective (coverMap i h) := by
  intro z w eq
  apply (fiveBasis d).repr.injective
  apply Finsupp.ext
  intro j
  apply Polynomial.map_injective i i.injective
  rw [←map_repr i h,←map_repr i h,eq]

theorem norm_commutes (z : Cover d) :
    Algebra.norm l[X] (coverMap i h z)=(Algebra.norm k[X] z).map i := by
  rw [Algebra.norm_eq_matrix_det (fiveBasis d),Algebra.norm_eq_matrix_det (fiveBasis e)]
  change _=mapRingHom i _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
  change (fiveBasis e).repr (coverMap i h z * fiveBasis e b) a=
    ((fiveBasis d).repr (z*fiveBasis d b) a).map i
  rw [←map_basis i h,←map_mul,map_repr]

variable [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)]
local instance freeSource : Module.Free k[X] (Cover d) := Module.Free.of_basis (fiveBasis d)
local instance finiteSource : Module.Finite k[X] (Cover d) := (basis d).finite
local instance freeTarget : Module.Free l[X] (Cover e) := Module.Free.of_basis (fiveBasis e)
local instance finiteTarget : Module.Finite l[X] (Cover e) := (basis e).finite

theorem map_norm_le (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) ≤ Ideal.relNorm l[X] (I.map (coverMap i h)) := by
  rw [Ideal.map_relNorm,Ideal.relNorm_apply]
  apply Ideal.span_mono
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨coverMap i h z,Ideal.mem_map_of_mem _ hz,?_⟩
  simp only [Function.comp_apply,Algebra.intNorm_eq_norm,norm_commutes]
  rfl

/-- Multiplicativity and a complementary ideal upgrade the inclusion of norm
ideals to equality. This allows arbitrary ramification and multiplicities. -/
theorem ideal_norm_commutes (I : Ideal (Cover d)) :
    (Ideal.relNorm k[X] I).map (mapRingHom i) = Ideal.relNorm l[X] (I.map (coverMap i h)) := by
  by_cases iz : I=⊥
  · simp [iz]
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot iz
  have divides : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  obtain ⟨J,hJ⟩ := divides
  have jn : J≠⊥ := by
    intro hj
    rw [hj,Ideal.mul_bot,Ideal.span_singleton_eq_bot] at hJ
    exact an hJ
  let F (H : Ideal (Cover d)) := (Ideal.relNorm k[X] H).map (mapRingHom i)
  let G (H : Ideal (Cover d)) := Ideal.relNorm l[X] (H.map (coverMap i h))
  have prod : F I*F J=G I*G J := by
    simp only [F,G,←Ideal.map_mul,←map_mul,←hJ,Ideal.map_span,Set.image_singleton,
      Ideal.relNorm_singleton,Algebra.intNorm_eq_norm,norm_commutes]
    rfl
  have fj : F J ≠ ⊥ := by
    exact (Ideal.map_eq_bot_iff_of_injective (Polynomial.map_injective i i.injective)).not.mpr
      ((Ideal.relNorm_eq_bot_iff (R:=k[X])).not.mpr jn)
  apply le_antisymm (map_norm_le i h I)
  change G I ≤ F I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right fj).mp
  apply Ideal.dvd_iff_le.mpr
  exact (Ideal.mul_mono_right (I:=G I) (map_norm_le i h J)).trans prod.symm.le

def classMap : ClassGroup (Cover d) →* ClassGroup (Cover e) :=
  ClassGroup.map (coverMap i h) (coverMap_injective i h)

def mappedPolynomial (p : k[X]⁰) : l[X]⁰ :=
  ⟨(p:k[X]).map i,mem_nonZeroDivisors_of_ne_zero <| fun hz =>
    nonZeroDivisors.coe_ne_zero p ((Polynomial.map_injective i i.injective)
      (hz.trans (map_zero (mapRingHom i)).symm))⟩

section Characters
variable {T U : Type*} [Field T] [Field U] [Algebra k T] [Algebra l U]
variable (f : T →+* U) (square : f.comp (algebraMap k T)=(algebraMap l U).comp i)
variable [Fact (Irreducible (branchPoly d))] [Fact (Irreducible (branchPoly e))]
variable (B : T) (hB : B^2=algebraMap k T d) (b : U) (hb : b^2=algebraMap l U e) (sign : f B=b)

include square in
theorem eval_map_commutes (v : T) (p : k[X]) :
    evalRoot (f v) (p.map i)=f (evalRoot v p) := by
  change (p.map i).eval₂ (algebraMap l U) (f v)=f (p.eval₂ (algebraMap k T) v)
  rw [eval₂_map,←square,hom_eval₂]

open ElevenBranchSymbol

omit [IsDedekindDomain (Cover d)] in
theorem signed_of_factor (p q : k[X]⁰) (n : ℕ)
    (fac : (p:k[X])=branchPoly d^n*(q:k[X])) (free : ¬branchPoly d∣(q:k[X])) :
    (signedSymbol B hB p:T)=evalRoot B (q:k[X])/evalRoot (-B) (q:k[X]) := by
  rw [←signed_unramified B hB q free]
  apply congrArg Units.val
  have same : symbol (branchPoly d) p=symbol (branchPoly d) q :=
    Units.ext ((symbol_of_factor _ _ fac free).trans (symbol_of_not_dvd _ _ free).symm)
  simp only [signedSymbol,MonoidHom.div_apply,MonoidHom.comp_apply,same]

omit [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)] in
include h square sign in
theorem signed_map (p : k[X]⁰) :
    signedSymbol b hb (mappedPolynomial i p)=
      Units.map f.toMonoidHom (signedSymbol B hB p) := by
  let q : k[X]⁰ := ⟨branchFreePart (branchPoly d) p,
    mem_nonZeroDivisors_of_ne_zero (branchFreePart_ne_zero _ _)⟩
  have free : ¬branchPoly d∣(q:k[X]) := not_dvd_branchFreePart _ _
  have fac : (p:k[X])=branchPoly d^multiplicity (branchPoly d) (p:k[X])*(q:k[X]) :=
    factor_branchFreePart _ _
  have free' : ¬branchPoly e∣(mappedPolynomial i q:l[X]) := by
    intro hd
    have hz := (branch_kernel b hb _).mpr hd
    change evalRoot b ((q:k[X]).map i)=0 at hz
    rw [←sign,eval_map_commutes i f square,map_eq_zero] at hz
    exact free ((branch_kernel B hB _).mp hz)
  have mf := congrArg (mapRingHom i) fac
  change (mappedPolynomial i p:l[X])=_ at mf
  simp only [map_mul,map_pow] at mf
  have bp : mapRingHom i (branchPoly d)=branchPoly e := by simp [branchPoly,h]
  rw [bp] at mf
  apply Units.ext
  rw [Units.coe_map]
  change _=f _
  rw [signed_of_factor b hb _ (mappedPolynomial i q) _ mf free',signed_of_factor B hB _ q _ fac free,
    map_div₀]
  change evalRoot b ((q:k[X]).map i)/evalRoot (-b) ((q:k[X]).map i)=_
  rw [←sign,←map_neg,eval_map_commutes i f square,eval_map_commutes i f square]

def fifthMap {T U : Type*} [Field T] [Field U] (f : T →+* U) : FifthClasses T →* FifthClasses U :=
  QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro x ⟨w,rfl⟩
    exact ⟨Units.map f.toMonoidHom w,(map_pow _ _ 5).symm⟩)

include square sign in
theorem character_map (P : ClassGroup (Cover d)) :
    curveCharacter b hb (classMap i h P)=fifthMap f (curveCharacter B hB P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap,ClassGroup.map_mk0,character_mk0,character_mk0,map_pow]
  congr 1
  let q := mappedPolynomial i (normGenerator I)
  rw [signed_generator_eq b hb _ q (by
    change Ideal.relNorm l[X] ((I:Ideal (Cover d)).map (coverMap i h))=_
    rw [←ideal_norm_commutes i h,←span_generator,Ideal.map_span,Set.image_singleton]
    rfl)]
  exact congrArg (QuotientGroup.mk' _) (signed_map i h f square B hB b hb sign (normGenerator I))

end Characters

omit [IsDedekindDomain (Cover d)] [IsDedekindDomain (Cover e)] in
theorem rotation_square (z : k) (hz : z^5=1) (w : l) (hw : w^5=1) (eq : i z=w) :
    (coverMap i h).comp (rotation d z hz).toRingHom=
      (rotation e w hw).toRingHom.comp (coverMap i h) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change coverMap i h (scaleHom d z hz (algebraMap k[X] _ p))=
      scaleHom e w hw (coverMap i h (algebraMap k[X] _ p))
    rw [AlgHom.commutes,map_base,AlgHom.commutes]
  · change coverMap i h (scaleHom d z hz (x d))=scaleHom e w hw (coverMap i h (x d))
    rw [scale_x,map_mul,map_base,map_C,eq,map_x,scale_x]

theorem rotate_commutes (z : k) (hz : z^5=1) (w : l) (hw : w^5=1) (eq : i z=w)
    (P : ClassGroup (Cover d)) :
    classMap i h (rotateClass z hz P)=rotateClass w hw (classMap i h P) := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  unfold classMap rotateClass
  rw [ClassGroup.map_mk0 (rotation d z hz).toRingHom (rotation d z hz).injective I,
    ClassGroup.map_mk0 (coverMap i h) (coverMap_injective i h) I,
    ClassGroup.map_mk0 (coverMap i h) (coverMap_injective i h) _,
    ClassGroup.map_mk0 (rotation e w hw).toRingHom (rotation e w hw).injective _]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change ((I:Ideal (Cover d)).map _).map _=((I:Ideal (Cover d)).map _).map _
  rw [Ideal.map_map,Ideal.map_map,rotation_square i h z hz w hw eq]

omit [IsDedekindDomain (Cover d)] in
theorem point_generators (a b : k) (hc : a^5=b^2-d) :
    pointIdeal a b hc=Ideal.span {x d-constMap d a,y d-constMap d b} := by
  let J : Ideal (Cover d) := Ideal.span {x d-constMap d a,y d-constMap d b}
  let proj := Ideal.Quotient.mk J
  let c := constMap d
  let ev := pointEvaluation a b hc
  have evx : ev (x d)=a := AdjoinRoot.lift_root ..
  have evc (s : k) : ev (c s)=s := by
    change pointEvaluation a b hc (algebraMap k[X] _ (C s))=_
    rw [pointEvaluation_base,eval_C]
  have evy : ev (y d)=b := by change pointEvaluation a b hc (algebraMap k[X] _ X)=_; rw [pointEvaluation_base,eval_X]
  have tx : proj (x d)=proj (c a) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have ty : proj (y d)=proj (c b) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have factor : proj=(proj.comp c).comp ev := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro q
        change proj (c q)=proj (c (ev (c q)))
        rw [evc]
      · change proj (y d)=proj (c (ev (y d)))
        rw [evy,ty]
    · change proj (x d)=proj (c (ev (x d)))
      rw [evx,tx]
  apply le_antisymm
  · intro u hzero
    change ev u=0 at hzero
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change proj u=0
    rw [factor,RingHom.comp_apply,hzero,map_zero]
  · apply Ideal.span_le.mpr
    intro u hu
    rcases hu with rfl|eq
    · change ev (x d-c a)=0
      rw [map_sub,evx,evc,sub_self]
    · obtain rfl : u=y d-c b := eq
      change ev (y d-c b)=0
      rw [map_sub,evy,evc,sub_self]

theorem point_class_map (a b : k) (hc : a^5=b^2-d) (a' b' : l) (hc' : a'^5=b'^2-e)
    (ha : i a=a') (hb : i b=b') :
    classMap i h (pointIdealClass a b hc)=pointIdealClass a' b' hc' := by
  rw [pointIdealClass,pointIdealClass,classMap,ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (coverMap i h) (pointIdeal a b hc)=pointIdeal a' b' hc'
  rw [point_generators,point_generators,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have mc (v : k) : coverMap i h (constMap d v)=constMap e (i v) := by
    change coverMap i h (algebraMap k[X] _ (C v))=_
    rw [map_base,map_C]; rfl
  simp only [map_sub,map_x,mc,ha,hb]
  change Ideal.span {_,coverMap i h (algebraMap k[X] _ X)-_}=_
  rw [map_base,map_X]
  rfl

section Ramified
open SeventeenConductorSupport SeventeenConductorUnits SeventeenLocalBranchField
open SeventeenLocalCurveCharacter SeventeenLocalUnitReduction SeventeenRamifiedGlobalStep
open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenOcticSamples
open SeventeenLocalFifthRoot SeventeenTraceField

def globalTrace : globalBase := ⟨z+z⁻¹,by
  change j (z+z⁻¹)=z+z⁻¹
  rw [map_add,map_inv₀,j_z,inv_inv,add_comm]⟩

theorem local_trace : localZ+localZ⁻¹=diskMap traceLift := by
  have rel : rootInt^2=algebraMap Integers SeventeenSampleCharacter.O17 integralTrace*rootInt-1 := by
    apply NumberField.RingOfIntegers.ext
    change zeta^2=(zeta+zeta⁻¹)*zeta-1
    rw [add_mul,inv_mul_cancel₀ (primitive.ne_zero (by decide))]
    ring
  have quad : z17^2=inclusion traceLift*z17-1 := by
    rw [traceLift,inclusion_of]
    simpa only [z17,map_pow,map_mul,map_sub,map_one] using congrArg (algebraMap _ A) rel
  have fieldQuad := congrArg toField quad
  simp only [map_pow,map_sub,map_one,map_mul] at fieldQuad
  change localZ^2=diskMap traceLift*localZ-1 at fieldQuad
  field_simp [localZ_primitive.ne_zero (by decide)]
  linear_combination fieldQuad

theorem symmetric_power_mem (n : ℕ) : localZ^n+(localZ⁻¹)^n∈small := by
  have base : localZ+localZ⁻¹∈small := local_trace ▸ (smallDisk traceLift).property
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero] using small.add_mem small.one_mem small.one_mem
  | one => simpa only [pow_one] using base
  | more n ih jh =>
    have eq : localZ^(n+2)+(localZ⁻¹)^(n+2)=
        (localZ+localZ⁻¹)*(localZ^(n+1)+(localZ⁻¹)^(n+1))-(localZ^n+(localZ⁻¹)^n) := by
      have hi : localZ*localZ⁻¹=1 := mul_inv_cancel₀ (localZ_primitive.ne_zero (by decide))
      simp only [pow_succ]
      linear_combination -(localZ^n+(localZ⁻¹)^n)*(hi)
    rw [eq]
    exact small.sub_mem (small.mul_mem base jh) ih

theorem generator_trace_mem (n : ℕ) : embedding (ζ^n+j (ζ^n))∈small := by
  have gen : ζ=z^7*ξ^3 := by
    change ζ=(ζ^5)^7*(ζ^17)^3
    rw [←pow_mul,←pow_mul,←pow_add,show 5*7+17*3=85+1 by decide,pow_succ,primitive85.pow_eq_one,one_mul]
  have spec : embedding ζ=localZ^7*xi^3 := by rw [gen,map_mul,map_pow,map_pow,embedding_z,embedding_xi]
  have conjSpec : embedding (j ζ)=(localZ⁻¹)^7*xi^3 := by
    rw [gen,map_mul j,map_pow j,map_pow j,j_z,j_xi,map_mul,map_pow,map_pow,map_inv₀,
      embedding_z,embedding_xi]
  rw [map_add,map_pow j,map_pow,map_pow,spec,conjSpec]
  simp only [mul_pow,←pow_mul,←add_mul]
  exact small.mul_mem (symmetric_power_mem _) (small.pow_mem root.property _)

/-- The global fixed field embeds in the local field generated by the real
completion and the fifth root of unity. -/
theorem fixed_mem (a : globalBase) : embedding (a:E)∈small := by
  have polynomial (p : ℚ[X]) : embedding (aeval ζ p+j (aeval ζ p))∈small := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have eq (u v : E) : (u+v)+j (u+v)=(u+j u)+(v+j v) := by rw [map_add]; abel
      rw [map_add (aeval ζ),eq,map_add]
      exact small.add_mem hp hq
    | monomial n r =>
      rw [aeval_monomial,map_mul j,j.commutes,←mul_add,map_mul,embedding.commutes]
      exact small.mul_mem (SubfieldClass.ratCast_mem small r) (generator_trace_mem n)
  obtain ⟨p,hp⟩ := (primitive85.powerBasis ℚ).exists_eq_aeval' (a:E)
  rw [IsPrimitiveRoot.powerBasis_gen] at hp
  have mem := polynomial p
  rw [←hp,show j (a:E)=(a:E) from a.property,map_add] at mem
  have e : embedding (a:E)=(embedding (a:E)+embedding (a:E))/2 := by ring
  rw [e]
  exact small.div_mem mem (by norm_num : (2:L)∈small)

def baseMap : globalBase →+* small :=
  (embedding.toRingHom.comp globalBase.subtype).codRestrict small (fun a => fixed_mem a)

theorem parameter_map : baseMap globalD=SeventeenLocalBranchField.d := by
  apply Subtype.ext
  exact (map_pow embedding (branch .oddRamified) 2).trans
    ((congrArg (fun x : L => x^2) embedding_ramified_branch).trans local_branch_square)

def localize := classMap baseMap parameter_map

theorem character_localize (P : ClassGroup (Cover globalD)) :
    SeventeenCurveDescent.localCharacter (localize P)=
      SeventeenUnitDetection.localization (SeventeenCurveDescent.globalCharacter P) :=
  character_map baseMap parameter_map embedding.toRingHom rfl _ rfl _ local_branch_square
    embedding_ramified_branch P

def globalRoot : globalBase := ⟨ξ,j_xi⟩

theorem globalRoot_map : baseMap globalRoot=root := Subtype.ext embedding_xi
theorem globalRoot_fifth : globalRoot^5=1 := baseMap.injective (by
  rw [map_pow,globalRoot_map,root_primitive.pow_eq_one,map_one])

theorem rotation_localize (P : ClassGroup (Cover globalD)) :
    localize (rotateClass globalRoot globalRoot_fifth P)=
      rotateClass root root_primitive.pow_eq_one (localize P) :=
  rotate_commutes baseMap parameter_map _ _ _ _ globalRoot_map P

private theorem map_integer_polynomial {V : Type*} [CommRing V] (m : V →+* L) (p : ℤ[X]) (v : V) :
    m (aeval v p)=aeval (m v) p := by
  simpa only [map_id] using map_aeval_eq_aeval_map (ψ:=m) (φ:=RingHom.id ℤ)
    (by apply RingHom.ext_int) p v

/-- Every real octic integer specializes through the same trace generator. -/
theorem integer_lift (w : Integers) :
    ∃ v : globalBase,baseMap v=smallDisk (ι five w) := by
  obtain ⟨p,hp⟩ := SeventeenReduction.traceBasis.exists_eq_aeval' w
  rw [SeventeenReduction.traceBasis_gen] at hp
  let f := small.subtype.comp baseMap
  let g := diskMap.comp (ι five)
  have tg : f globalTrace=g integralTrace := by
    change embedding (z+z⁻¹)=diskMap traceLift
    rw [map_add,map_inv₀,embedding_z,local_trace]
  refine ⟨aeval globalTrace p,Subtype.ext ?_⟩
  change f (aeval globalTrace p)=g w
  rw [hp,map_integer_polynomial f,map_integer_polynomial g,tg]

/-- A disk class with the coordinates furnished by a primitive integer
solution comes from an actual global point class. -/
theorem rational_disk (t : R) (w : Integers) (u v : ℤ) (_hu : u≠0)
    (hx : xCoord t=4*diskMap (ι five w)/(u:L)^2)
    (hy : yCoord t=16*(v:L)/(u:L)^5) : diskClass t∈Set.range localize := by
  classical
  by_cases ht : t=0
  · exact ⟨1,by simp [diskClass,ht]⟩
  obtain ⟨lifted,hl⟩ := integer_lift w
  let gx : globalBase := 4*lifted/(u:globalBase)^2
  let gy : globalBase := 16*(v:globalBase)/(u:globalBase)^5
  have mx : baseMap gx=diskX t := by
    simp only [gx,map_div₀,map_mul,map_ofNat,map_pow,map_intCast,hl]
    exact Subtype.ext hx.symm
  have my : baseMap gy=diskY t := by
    simp only [gy,map_div₀,map_mul,map_ofNat,map_pow,map_intCast]
    exact Subtype.ext hy.symm
  have hc : gx^5=gy^2-globalD := baseMap.injective (by
    rw [map_pow,map_sub,map_pow,parameter_map,mx,my]; exact diskEquation ht)
  refine ⟨pointIdealClass gx gy hc,?_⟩
  rw [diskClass,dite_eq_right ht]
  exact point_class_map baseMap parameter_map _ _ hc _ _ _ mx my

end Ramified
end
end Proofs.Beal.SeventeenCurveLocalization
