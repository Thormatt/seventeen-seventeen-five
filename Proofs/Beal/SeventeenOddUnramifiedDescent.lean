module

public import Proofs.Beal.SeventeenOddUnramifiedLocalization
import all Proofs.Beal.SeventeenOcticJacobian
import all Proofs.Beal.SeventeenLocalInterpolation
public import Proofs.Beal.SeventeenGlobalIsogenyLift
import all Proofs.Beal.SeventeenFunctionNormTransfer
import all Proofs.Beal.SeventeenReducedCharacter
import all Proofs.Beal.SeventeenClassCriterion
import Mathlib.Tactic

/-! # Global isogeny descent on the odd unramified curve -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddUnramifiedDescent

open Polynomial ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization
open SeventeenFunctionNormTransfer SeventeenReducedCharacter SeventeenSplitFunctionNorm
open SeventeenConductorSupport SeventeenRotationKernel SeventeenCyclicIdealLift
open SeventeenKummerEvaluation SeventeenOddUnramifiedLocalization SeventeenUnitDetection
open SeventeenLocalBranchField SeventeenClassCriterion
noncomputable section

private theorem global_ne : globalParam≠0 := fun h => global_nonsquare 0 (by simp [h])
local instance : Module.Free globalBase[X] (Cover globalParam) := Module.Free.of_basis (basis globalParam).basis
local instance : Module.Finite globalBase[X] (Cover globalParam) := (basis globalParam).finite
local instance : IsDedekindDomain (Curve globalParam) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr global_ne)

private theorem rootG : IsPrimitiveRoot globalRoot 5 :=
  IsPrimitiveRoot.of_map_of_injective (f:=baseMap) (globalRoot_map ▸ root_primitive) baseMap.injective

def turnG : Global →+ Global := (rotateClass (d:=globalParam) globalRoot globalRoot_fifth).toAdditive
def turnL : Local →+ Local := (rotateClass (d:=localParam) root root_primitive.pow_eq_one).toAdditive

theorem loc_turn (P : Global) : loc (turnG P)=turnL (loc P) :=
  rotate_commutes baseMap (show baseMap globalParam=localParam by rfl) _ _ _ _ globalRoot_map P.toMul

theorem local_kernel (P : Local) : charL.toAdditive (P-turnL P)=0 :=
  character_isogeny betaLocal beta_local_square root root_primitive.pow_eq_one P.toMul

private structure Representative (P : Global) where
  u : globalBase[X]
  v : globalBase[X]
  monic : u.Monic
  degree : u.natDegree≤2
  curve : u∣branchPolynomial (-globalParam)-v^2
  coeff_ne : u.coeff 0≠0
  unit : Eˣ
  value_eq : (unit:E)=value (u.map globalBase.subtype) (v.map globalBase.subtype) beta
  character_eq : charG P.toMul=globalClass unit
  pair_eq : P.toMul=pairClass globalParam u v

private theorem reduced (P : Global) : Nonempty (Representative P) := by
  let f := ClassGroup.mulEquiv (curveEquiv globalParam).symm
  obtain ⟨u,v,mon,deg,_,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (f.symm P.toMul)
  have pp : P.toMul=pairClass globalParam u v := f.symm_apply_eq.mp rep
  have c : u∣branchPolynomial (-globalParam)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cn := constant_ne_zero global_nonsquare (by simpa [branchPolynomial] using c)
  obtain ⟨a,ha,ev⟩ := character_pair beta beta_square global_ne u v mon c cn
  exact ⟨⟨u,v,mon,deg,c,cn,a,ha,pp ▸ ev,pp⟩⟩

/-- Conductor-85 arithmetic places ordinary descent evaluations of the odd unramified
curve in the same restricted group of units as the other twists. -/
theorem global_mem (classes : NoInvertedFiveTorsion) (P : Global) :
    charG P.toMul∈unitClasses := by
  obtain ⟨r⟩ := reduced P
  have c : r.u∣X^5+C globalParam-r.v^2 := by simpa [branchPolynomial] using r.curve
  have mapped := map_dvd (mapRingHom globalBase.subtype) c
  rw [r.character_eq]
  apply class_mem classes .oddUnramified (r.monic.map _) ((natDegree_map_le).trans r.degree)
    (global_fixed r.u) (global_fixed r.v) _ r.unit r.value_eq
  simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,map_C,show globalBase.subtype globalParam=(branch .oddUnramified)^2 from beta_square.symm]
    using mapped

/-- Take the ordinate norm of a reduced graph and descend through its
constant splitting field. The degree is prime to five since the graph has
at most two abscissae and the conductor field has degree 64. -/
private theorem graph_norm {P : Global} (r : Representative P) (fifth : ∃ w : E, w^5=(r.unit:E)) :
    ∃ p : globalBase[X], p.Monic ∧ Ideal.relNorm globalBase[X] (graph globalParam r.u r.v)=Ideal.span {p} ∧
      HasNorm globalParam (algebraMap globalBase[X] (RatFunc globalBase) p) := by
  classical
  let U := r.u.map globalBase.subtype
  let L := U.SplittingField
  let i := algebraMap E L
  let : SMul globalBase L := Algebra.toSMul
  let : Module globalBase L := Algebra.toModule
  have comp : algebraMap globalBase L=i.comp globalBase.subtype := IsScalarTower.algebraMap_eq globalBase E L
  let : FiniteDimensional globalBase E := Module.Finite.of_restrictScalars_finite ℚ globalBase E
  let : FiniteDimensional globalBase L := Module.Finite.trans E L
  let e := i beta
  have he : algebraMap globalBase L globalParam=e^2 := by
    rw [comp,RingHom.comp_apply,show globalBase.subtype globalParam=beta^2 from beta_square.symm,map_pow]
  have en : e≠0 := fun h => (map_ne_zero (algebraMap globalBase L)).mpr global_ne
    (he.trans (by rw [h,zero_pow (by decide : 2≠0)]))
  let : IsDedekindDomain (Cover (e^2)) := cover_dedekind (pow_ne_zero 2 en)
  have rank := splitting_rank U ((natDegree_map_le).trans r.degree)
  change Module.finrank E L≤2 at rank
  have pos := Module.finrank_pos (R:=E) (M:=L)
  have cop : (Module.finrank globalBase L).Coprime 5 := by
    rw [←Module.finrank_mul_finrank globalBase E L,Nat.coprime_mul_iff_left]
    refine ⟨base_degree,?_⟩
    rcases (show Module.finrank E L=1 ∨ Module.finrank E L=2 by omega) with h|h <;> rw [h] <;> decide
  have sp : (r.u.map (algebraMap globalBase L)).Splits := by
    rw [comp]; simpa only [U,Polynomial.map_map] using SplittingField.splits U
  have lifted : ∃ w : L, w^5=value (r.u.map (algebraMap globalBase L)) (r.v.map (algebraMap globalBase L)) e := by
    obtain ⟨w,hw⟩ := fifth
    refine ⟨i w,?_⟩
    rw [comp]
    simpa only [map_pow,value_map,Polynomial.map_map] using congrArg i (hw.trans r.value_eq)
  exact descend_graph globalParam e _ (rootG.map_of_injective (algebraMap globalBase L).injective)
    he en cop r.u r.v r.monic r.degree r.coeff_ne r.curve sp lifted

/-- Trivial ordinary evaluation implies an actual global isogeny preimage
over the fixed field, using the forward fifth-root rotation. -/
theorem global_lift (P : Global) (zero : charG P.toMul=1) :
    ∃ Q : Global, Q-turnG Q=P := by
  obtain ⟨r⟩ := reduced P
  have one : (QuotientGroup.mk' (fifthPowers E)) r.unit=1 := r.character_eq.symm.trans zero
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp one
  obtain ⟨p,hp,span,hn⟩ := graph_norm r ⟨(w:E),congrArg Units.val hw⟩
  obtain ⟨a,b,an,bn,eq⟩ := SeventeenGlobalIsogenyLift.clear_norm globalParam p hp.ne_zero hn
  have nrm : Ideal.relNorm globalBase[X] (graph globalParam r.u r.v)*Ideal.span {Algebra.norm globalBase[X] b}=
      Ideal.span {Algebra.norm globalBase[X] a} := by rw [span,Ideal.span_singleton_mul_span_singleton,eq]
  obtain ⟨Q,hQ⟩ := norm_lift globalParam globalRoot rootG (graphIdeal globalParam r.u r.v) a b an bn nrm
  have rep : pairClass globalParam r.u r.v=ClassGroup.mk0 (graphIdeal globalParam r.u r.v) := ClassGroup.mulEquiv_mk0 _ _
  exact ⟨Additive.ofMul Q,Additive.toMul.injective (hQ.trans (rep.symm.trans r.pair_eq.symm))⟩

open Polynomial ElevenMumfordReduce ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization SeventeenLocalBranchField
open SeventeenRotationKernel SeventeenCyclicIdealLift SeventeenOddUnramifiedLocalization
open SeventeenUnitDetection SeventeenRamifiedGlobalStep SeventeenOddUnramifiedDisk
open SeventeenOddUnramifiedRelation SeventeenFiveCompletion SeventeenDiskRelations
open scoped nonZeroDivisors

private theorem lnz : localParam≠0 := fun h => local_nonsquare 0 (by simp [h])
local instance : IsDedekindDomain (Curve localParam) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr lnz)

private theorem fixed (P : ClassGroup (Cover localParam))
    (fix : rotateClass root root_primitive.pow_eq_one P=P) : P=1 := by
  let e := ClassGroup.mulEquiv (curveEquiv localParam).symm
  obtain ⟨u,v,mon,deg,_,cu,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (e.symm P)
  have pp : P=pairClass localParam u v := e.symm_apply_eq.mp rep
  rw [pp,rotate_pair] at fix
  let s := substitute root u
  have hn := root_primitive.ne_zero (by decide : 5≠0)
  have sd : s.natDegree=u.natDegree := by rw [show s=u.comp (C root*X) from rfl,natDegree_comp,
    natDegree_C_mul_X _ hn,mul_one]
  have sn : s≠0 := fun h => mon.ne_zero ((comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hn)).mp h)
  have cv : u∣branchPolynomial (-localParam)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cu
  have ce : (branchPolynomial (-localParam)).comp (C root*X)=branchPolynomial (-localParam) := by
    simp only [branchPolynomial,sub_comp,pow_comp,X_comp,C_comp,mul_pow,←map_pow,root_primitive.pow_eq_one,
      map_one,one_mul]
  have cs := map_dvd (compRingHom (C root*X)) cv
  simp only [coe_compRingHom_apply,sub_comp,pow_comp,ce] at cs
  obtain ⟨coef,hcoef⟩ := reduced_abscissas (branchPolynomial_squarefree (neg_ne_zero.mpr lnz))
    two_ne_zero mon.ne_zero sn deg (sd ▸ deg) cv cs (e.injective fix.symm)
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp coef.isUnit
  rw [←ha] at hcoef
  have c0 := SeventeenKummerEvaluation.constant_ne_zero local_nonsquare (by simpa [branchPolynomial] using cv)
  rw [coeff_zero_eq_eval_zero] at c0
  have hz := congrArg (eval 0) hcoef
  change _=(u.comp (C root*X)).eval 0 at hz
  simp only [eval_comp,eval_mul,eval_C,eval_X,mul_zero] at hz
  have a1 : a=1 := mul_left_cancel₀ c0 (hz.trans (mul_one _).symm)
  have lc := congrArg leadingCoeff hcoef
  change _=(u.comp (C root*X)).leadingCoeff at lc
  rw [leadingCoeff_mul,mon.leadingCoeff,one_mul,leadingCoeff_C,leadingCoeff_comp (by rw [natDegree_C_mul_X _ hn]; decide),
    mon.leadingCoeff,one_mul,leadingCoeff_C_mul_X,a1] at lc
  have h5 := root_primitive.dvd_of_pow_eq_one _ lc.symm
  have u1 := mon.natDegree_eq_zero.mp (show u.natDegree=0 by omega)
  rw [pp,u1,pairClass,SeventeenOcticJacobian.pair_one,map_one]

def step (P : Local) := P-turnL P
theorem step_injective : Function.Injective step := by
  intro p q eq
  have same : rotateClass root root_primitive.pow_eq_one (p.toMul/q.toMul)=p.toMul/q.toMul := by
    rw [_root_.map_div]
    exact (div_eq_div_iff_div_eq_div.mp (congrArg Additive.toMul eq)).symm
  exact Additive.toMul.injective (div_eq_one.mp (fixed _ same))

private theorem orbit (x : Local) :
    x+turnL x+turnL (turnL x)+turnL (turnL (turnL x))+turnL (turnL (turnL (turnL x)))=0 := by
  let v := x+turnL x+turnL (turnL x)+turnL (turnL (turnL x))+turnL (turnL (turnL (turnL x)))
  have h : turnL (turnL (turnL (turnL (turnL x))))=x :=
    class_period localParam root root_primitive x.toMul
  have invariant : turnL v=v := by simp only [v,map_add,h]; abel
  exact Additive.toMul.injective (fixed v.toMul (congrArg Additive.toMul invariant))

private theorem fourth (x : Local) : step (step (step (step x)))=
    -turnL (5 • x)+turnL (turnL (5 • x))-turnL (turnL (turnL (5 • x))) := by
  simp only [step,map_sub,map_nsmul]
  linear_combination (norm := abel) orbit x

theorem five_injective : Function.Injective (fun p : Local => (5:ℕ) • p) := by
  intro x y eq
  change (5:ℕ) • x=(5:ℕ) • y at eq
  apply step_injective
  apply step_injective
  apply step_injective
  apply step_injective
  rw [fourth,fourth,eq]

def trace := traceClass.comp charL.toAdditive

theorem trace_divisor (z : DiskSums) : trace (SeventeenOddUnramifiedLocalization.divisor z)=readings z := by
  have fixedOrd (t : R) : conjugateClass (SeventeenOddUnramifiedRelation.ordinary t)=SeventeenOddUnramifiedRelation.ordinary t := by
    apply congrArg (fun v : SeventeenLocalUnitReduction.Lˣ => SeventeenLocalCurveCharacter.unitClass v)
    exact Units.ext (conjugate.commutes (algebraMap SeventeenLocalFifthRoot.A SeventeenLocalFifthRoot.H
      (SeventeenOddUnramifiedRelation.factor false t:SeventeenLocalFifthRoot.A)))
  have fixedSum : conjugateClass.comp readings=readings := by
    apply FreeAbelianGroup.lift_ext (β:=LocalClasses)
    intro t
    simpa only [AddMonoidHom.comp_apply,readings,FreeAbelianGroup.lift_apply_of] using fixedOrd t
  change traceClass (charL.toAdditive (SeventeenOddUnramifiedLocalization.divisor z))=_
  rw [divisor_character]
  change (3:ℕ) • (readings z+conjugateClass (readings z))=_
  rw [show conjugateClass (readings z)=readings z from DFunLike.congr_fun fixedSum z]
  calc
    _ = (5:ℕ) • readings z+readings z := by abel
    _ = _ := by rw [SeventeenLocalDivisionPoint.exponent]; exact _root_.zero_add (readings z)

/-- The localization image is closed under division by every power of five,
under precisely the conductor-85 ideal-class hypothesis. -/
theorem global_saturated (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    (m : ℕ) (q : Local) (global : (5^m:ℕ) • q∈Set.range loc) : q∈Set.range loc := by
  have lift (x : Local) (hx : step x∈Set.range loc) : x∈Set.range loc := by
    obtain ⟨p,hp⟩ := hx
    let u : Additive unitClasses := Additive.ofMul ⟨charG p.toMul,SeventeenOddUnramifiedDescent.global_mem classes p⟩
    have det : restrictClasses u=0 := by
      rw [←show charL.toAdditive (loc p)=restrictClasses u from character_loc p,hp]
      exact SeventeenOddUnramifiedDescent.local_kernel x
    have trivial := restrictClasses_injective (det.trans restrictClasses.map_zero.symm)
    have zero : charG p.toMul=1 := congrArg (fun t : Additive unitClasses => t.toMul.val) trivial
    obtain ⟨w,hw⟩ := SeventeenOddUnramifiedDescent.global_lift p zero
    refine ⟨w,step_injective ?_⟩
    change loc w-turnL (loc w)=step x
    rw [←loc_turn,←map_sub,hw,hp]
  induction m generalizing q with
  | zero => simpa only [pow_zero,one_smul] using global
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih ((5:ℕ) • q) (by simpa only [pow_succ,mul_smul] using global)
    apply lift q
    apply lift (step q)
    apply lift (step (step q))
    apply lift (step (step (step q)))
    rw [fourth,←hp]
    exact ⟨-turnG p+turnG (turnG p)-turnG (turnG (turnG p)),by simp only [map_sub,map_add,map_neg,loc_turn]⟩

theorem trace_zero (classes : SeventeenClassCriterion.NoInvertedFiveTorsion) (m : ℕ) (q : Local)
    (global : (5^m:ℕ) • q∈Set.range loc) : trace q=0 := by
  obtain ⟨p,rfl⟩ := global_saturated classes m q global
  let u : Additive unitClasses := Additive.ofMul ⟨charG p.toMul,SeventeenOddUnramifiedDescent.global_mem classes p⟩
  exact (congrArg traceClass (show charL.toAdditive (loc p)=restrictClasses u from character_loc p)).trans
    (trace_restricted u)

/-- The local geometric condition is stated for arbitrary finite integer
combinations and the original normalized primitives of the odd unramified curve. -/
def TorsionComparison : Prop :=
  ∀ (P : Primitives) (z : DiskSums), integrals P.D P.I z=0 → IsOfFinAddOrder (SeventeenOddUnramifiedLocalization.divisor z)

theorem excluded (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    (compare : TorsionComparison) {a b c : ℤ} (prim : Int.gcd (Int.gcd a b) c=1)
    (away : ¬(17:ℤ)∣a+b) (odd : ¬(2:ℤ)∣a*b) : a^17+b^17≠c^5 := by
  intro eqn
  obtain ⟨P⟩ := SeventeenOddUnramifiedDisk.primitives_exist
  obtain ⟨u,n,m,w,pt,z,hs,_,hc,eq⟩ := solution_relation P prim eqn away odd
  have nu : u≠0 := fun h => away (by rw [hs,h,zero_pow (by decide)]; exact dvd_zero _)
  let T := (u:SeventeenFiveCompletion.R)*(pt.scale:SeventeenFiveCompletion.R)
  let D := FreeAbelianGroup.of T
  let Q := SeventeenOddUnramifiedLocalization.divisor z
  let A := SeventeenOddUnramifiedLocalization.divisor D
  have finite : IsOfFinAddOrder (A-(5^m:ℕ) • Q) := by
    have h := compare P (D-(5^m:ℕ) • z) (by rw [map_sub,map_nsmul,eq,sub_self])
    simpa only [A,Q,map_sub,map_nsmul] using h
  obtain ⟨y,hy,hc'⟩ := SeventeenDivision.correct_torsion (L:=Local) (V:=LocalClasses) trace SeventeenLocalDivisionPoint.exponent
    (p:=A) (q:=Q) (m:=m)
    (SeventeenLocalInterpolation.order_prime_to_five five_injective finite) (addOrderOf_nsmul_eq_zero _)
  have range : (5^m:ℕ) • y∈Set.range loc := by
    rw [hy]
    simpa only [A,D,T,SeventeenOddUnramifiedLocalization.divisor,FreeAbelianGroup.lift_apply_of] using global_point pt nu
  exact hc ((trace_divisor z).symm.trans (hc'.symm.trans (trace_zero classes m y range)))

end
end Proofs.Beal.SeventeenOddUnramifiedDescent
