module

public import Proofs.Beal.SeventeenRotationKernel

/-! # The octic local curve group in ramified exponent-17 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenOcticJacobian

open Polynomial SeventeenCurveDescent SeventeenCurveLocalization SeventeenRotationKernel
open ElevenAffineRing ElevenMumfordReduce
open scoped nonZeroDivisors
noncomputable section

section Extension
variable {k l : Type*} [Field k] [Field l] (i : k →+* l) {a : k} {b : l} (h : i a=b)

theorem map_atX (p : k[X]) : coverMap i h (atX a p)=atX b (p.map i) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,Polynomial.map_add,hf,hg]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_pow]
    rw [show atX a (C c)=algebraMap k[X] _ (C c) from eval₂_C ..,
      show atX a X=x a from eval₂_X ..,map_base,map_C,map_x,
      show atX b (C (i c))=algebraMap l[X] _ (C (i c)) from eval₂_C ..,
      show atX b X=x b from eval₂_X ..]

variable [IsDedekindDomain (Cover a)] [IsDedekindDomain (Cover b)]
  [IsDedekindDomain (Curve a)] [IsDedekindDomain (Curve b)]

theorem map_pair (u v : k[X]) :
    classMap i h (pairClass a u v)=pairClass b (u.map i) (v.map i) := by
  unfold pairClass mumfordClass classMap
  rw [ClassGroup.mulEquiv_mk0,ClassGroup.map_mk0 (coverMap i h) (coverMap_injective i h),
    ClassGroup.mulEquiv_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (coverMap i h) (Ideal.map (fromCurve a) (mumfordIdeal (-a) u v))=
    Ideal.map (fromCurve b) (mumfordIdeal (-b) _ _)
  simp only [mumfordIdeal,Ideal.map_span,Set.image_pair,map_sub,fromCurve_poly,fromCurve_y,map_atX]
  have yy : coverMap i h (y a)=y b := by change coverMap i h (algebraMap k[X] _ X)=_; rw [map_base,map_X]; rfl
  rw [yy]

private theorem pair_one {K : Type*} [Field K] (s : K) [IsDedekindDomain (Curve s)] (v : K[X]) :
    mumfordClass (-s) 1 v=1 := by
  rw [mumfordClass,ClassGroup.mk0_eq_one_iff]
  change (mumfordIdeal (-s) 1 v).IsPrincipal
  simp only [mumfordIdeal,map_one,Ideal.span_insert,Ideal.span_singleton_one,top_sup_eq]
  exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩

/-- For smooth quintics, extension of the constant field detects the identity
class. A reduced monic abscissa that becomes a unit upstairs already equals one. -/
theorem classMap_injective [CharZero l] (bn : b≠0) : Function.Injective (classMap i h) := by
  apply (injective_iff_map_eq_one _).mpr
  intro P hp
  let e := ClassGroup.mulEquiv (curveEquiv a).symm
  obtain ⟨u,v,mon,deg,_,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass a u v := e.symm_apply_eq.mp rep
  rw [pp,map_pair] at hp
  let f := ClassGroup.mulEquiv (curveEquiv b).symm
  have eq : mumfordClass (-b) (u.map i) (v.map i)=mumfordClass (-b) 1 0 := by
    rw [pair_one]
    exact f.injective (hp.trans (map_one f).symm)
  have cv' : u∣branchPolynomial (-a)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cvmap := map_dvd (mapRingHom i) cv'
  have cm : (branchPolynomial (-a)).map i=branchPolynomial (-b) := by simp [branchPolynomial,h]
  change u.map i∣(branchPolynomial (-a)-v^2).map i at cvmap
  rw [Polynomial.map_sub,Polynomial.map_pow,cm] at cvmap
  have assoc := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr bn))
    two_ne_zero (mon.map i).ne_zero one_ne_zero
    (by simpa only [natDegree_map_eq_of_injective i.injective] using deg) (by simp)
    cvmap (one_dvd _) eq
  have u1 : u=1 := Polynomial.map_injective i i.injective (by
    rw [Polynomial.map_one]; exact eq_of_monic_of_associated (mon.map i) monic_one assoc)
  rw [pp,u1,pairClass,pair_one,map_one]

end Extension

section Octic
open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenLocalCurveCharacter
open SeventeenLocalBranchField SeventeenLocalUnitReduction

instance octicIsDomain : IsDomain R := diskMap_injective.isDomain diskMap

abbrev Octic := FractionRing R
abbrev whole := algebraMap R Octic

def diskInclusion : R →+* small :=
  diskMap.codRestrict small fun t => (smallDisk t).property

theorem diskInclusion_injective : Function.Injective diskInclusion :=
  fun _ _ e => diskMap_injective (congrArg Subtype.val e)

def fieldInclusion : Octic →+* small := IsFractionRing.lift diskInclusion_injective

theorem field_whole (t : R) : fieldInclusion (whole t)=smallDisk t :=
  IsFractionRing.lift_algebraMap _ _

instance octicCharZero : CharZero Octic := by
  constructor
  intro x y eq
  exact Nat.cast_injective (R:=small) (by simpa only [map_natCast] using congrArg fieldInclusion eq)

def parameter : Octic := whole (curveConstant five)
theorem parameter_local : fieldInclusion parameter=d := field_whole _
private theorem target_ne_zero : d≠0 := fun hz => no_branch 0 (by simp [hz])
theorem parameter_ne_zero : parameter≠0 := fun e => target_ne_zero (parameter_local ▸ e ▸ map_zero fieldInclusion)

instance octicCurveDedekind : IsDedekindDomain (Curve parameter) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr parameter_ne_zero)
instance octicCoverDedekind : IsDedekindDomain (Cover parameter) := cover_dedekind parameter_ne_zero
local instance : IsDedekindDomain (Curve d) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr target_ne_zero)

abbrev OcticGroup := Additive (ClassGroup (Cover parameter))
def inclusion : OcticGroup →+ LocalGroup := (classMap fieldInclusion parameter_local).toAdditive

theorem inclusion_injective : Function.Injective inclusion :=
  fun _ _ e => Additive.toMul.injective
    (classMap_injective fieldInclusion parameter_local target_ne_zero (congrArg Additive.toMul e))

def abscissa (t : R) : Octic := whole origin+(whole t)⁻¹^2
def ordinate (t : R) : Octic := whole (SeventeenFiveCompletion.ordinate t)/(whole t)^5

theorem abscissa_map (t : R) : fieldInclusion (abscissa t)=diskX t := by
  simp only [abscissa,diskX,map_add,map_pow,map_inv₀,field_whole]
theorem ordinate_map (t : R) : fieldInclusion (ordinate t)=diskY t := by
  simp only [ordinate,diskY,map_div₀,map_pow,field_whole]

theorem on_curve {t : R} (ht : t≠0) : abscissa t^5=ordinate t^2-parameter :=
  fieldInclusion.injective (by rw [map_pow,map_sub,map_pow,abscissa_map,ordinate_map,parameter_local]; exact diskEquation ht)

def point (t : R) : OcticGroup := by
  classical
  exact Additive.ofMul (if h : t=0 then 1 else pointIdealClass (abscissa t) (ordinate t) (on_curve h))

theorem point_maps (t : R) : inclusion (point t)=Additive.ofMul (diskClass t) := by
  classical
  apply Additive.toMul.injective
  by_cases ht : t=0
  · change classMap fieldInclusion parameter_local (if _ : t=0 then 1 else _)=diskClass t
    simp [ht,diskClass]
  · change classMap fieldInclusion parameter_local (if _ : t=0 then 1 else _)=diskClass t
    simp only [dite_eq_right ht,diskClass]
    exact point_class_map fieldInclusion parameter_local _ _ (on_curve ht) _ _ _ (abscissa_map _) (ordinate_map _)

theorem point_value (t : R) :
    localCharacter.toAdditive (inclusion (point t))=ordinaryClass t := by
  rw [point_maps]; exact local_eval_disk t

theorem octic_five_injective : Function.Injective (fun P : OcticGroup => (5:ℕ) • P) :=
  five_injective_on_base localMumford inclusion inclusion_injective

open SeventeenConductorSupport SeventeenUnitDetection SeventeenRamifiedGlobalStep
open SeventeenOcticPrimitives SeventeenDiskPrimitives
open scoped PowerSeries

abbrev GlobalGroup := Additive (ClassGroup (Cover globalD))

def globalRotate : GlobalGroup →+ GlobalGroup :=
  let r := (rotateClass (d:=globalD) globalRoot globalRoot_fifth).toAdditive
  r.comp (r.comp (r.comp r))

/-- The two outstanding statements about the global group, with its actual
character and the rotation used by the local obstruction. -/
structure GlobalInput : Prop where
  evaluation (P : GlobalGroup) : ∃ (u v : E[X]) (a : Eˣ),
    u.Monic ∧ u.natDegree≤2 ∧ u.map j.toRingHom=u ∧ v.map j.toRingHom=v ∧
    u ∣ X^5+C ((branch .oddRamified)^2)-v^2 ∧
    (a:E)=SeventeenKummerEvaluation.value u v (branch .oddRamified) ∧
    SeventeenCurveDescent.globalCharacter P.toMul=globalClass a
  lift (P : GlobalGroup) : SeventeenCurveDescent.globalCharacter P.toMul=1 →
    ∃ Q : GlobalGroup, Q-globalRotate Q=P

def geometry (g : GlobalInput) : DescentGeometry GlobalGroup LocalGroup where
  loc := localize.toAdditive
  rotation := localMumford
  globalRotate := globalRotate
  rotate_commutes P := geometric_localizes P.toMul
  globalEval := SeventeenCurveDescent.globalCharacter.toAdditive
  localEval := localCharacter.toAdditive
  reduced P := g.evaluation P.toMul
  eval_commutes P := character_localize P.toMul
  local_kernel := geometric_kernel
  global_exact := g.lift

/-- The only remaining local data are a compact topology on the octic group
and its logarithm comparison. The logarithm target and chart are arbitrary
provided the stated continuity, torsion and disk identities hold. -/
structure LogarithmInput (W : Type*) (oct : TopologicalSpace OcticGroup)
    [AddCommGroup W] [TopologicalSpace W] where
  logarithm : OcticGroup →+ W
  chart : R × R →+ W
  continuous_log : Continuous logarithm
  continuous_chart : Continuous chart
  torsion_kernel (P) : logarithm P=0 → IsOfFinAddOrder P
  coordinates (S F : R⟦X⟧) (D : IntegratedDifferential F 2) (I : IntegratedDifferential F 0) :
    PowerSeries.constantCoeff S=1 → S*F=1 →
    S^2=(1+PowerSeries.C origin*PowerSeries.X^2)^5+PowerSeries.C (curveConstant five)*PowerSeries.X^10 →
    ∀ t, logarithm (point t)=chart (D.value 0 t,I.value 0 t)

variable {W : Type*} {oct : TopologicalSpace OcticGroup} [AddCommGroup W] [TopologicalSpace W]

def diskGeometry (g : GlobalInput) (L : LogarithmInput W oct) : DiskGeometry (geometry g) OcticGroup W where
  inclusion := inclusion
  faithful := inclusion_injective
  point := point
  logarithm := L.logarithm
  chart := L.chart
  cont_log := L.continuous_log
  cont_chart := L.continuous_chart
  torsion_kernel := L.torsion_kernel
  coords := L.coordinates
  eval_disk := point_value
  rational_point t w u v hu hx hy := by
    rw [point_maps]
    obtain ⟨P,hP⟩ := rational_disk t w u v hu hx hy
    exact ⟨Additive.ofMul P,congrArg Additive.ofMul hP⟩

/-- Ramified odd exclusion on the concrete global and octic curve groups,
conditional only on the named global arithmetic and analytic statements. -/
theorem ramified_odd_excluded [CompactSpace OcticGroup] [T2Space W]
    (g : GlobalInput) (L : LogarithmInput W oct) (hs : SeventeenStickelberger.StickelbergerRelation)
    (hr : SeventeenStickelberger.RealNormRelation) {a b c : ℤ}
    (nonzero : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (h17 : (17:ℤ)∣a+b)
    (odd : ¬(2:ℤ)∣a*b) : a^17+b^17≠c^5 :=
  SeventeenRamifiedGlobalStep.ramified_odd_excluded (geometry g) hs hr (diskGeometry g L)
    nonzero prim h17 odd

end Octic
end
end Proofs.Beal.SeventeenOcticJacobian
