module

public import Proofs.Beal.SeventeenEvenLocalization
public import Proofs.Beal.SeventeenGlobalIsogenyLift
import all Proofs.Beal.SeventeenFunctionNormTransfer
import all Proofs.Beal.SeventeenReducedCharacter
import all Proofs.Beal.SeventeenClassCriterion
import Mathlib.Tactic

/-! # Global isogeny descent on the even curve -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenGlobalLift

open Polynomial ElevenAffineRing SeventeenCurveDescent SeventeenCurveLocalization
open SeventeenFunctionNormTransfer SeventeenReducedCharacter SeventeenSplitFunctionNorm
open SeventeenConductorSupport SeventeenRotationKernel SeventeenCyclicIdealLift
open SeventeenKummerEvaluation SeventeenEvenLocalization SeventeenUnitDetection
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

/-- Conductor-85 arithmetic places ordinary descent evaluations of the even
curve in the same restricted group of units as the other twists. -/
theorem global_mem (classes : NoInvertedFiveTorsion) (P : Global) :
    charG P.toMul∈unitClasses := by
  obtain ⟨r⟩ := reduced P
  have c : r.u∣X^5+C globalParam-r.v^2 := by simpa [branchPolynomial] using r.curve
  have mapped := map_dvd (mapRingHom globalBase.subtype) c
  rw [r.character_eq]
  apply class_mem classes .evenUnramified (r.monic.map _) ((natDegree_map_le).trans r.degree)
    (global_fixed r.u) (global_fixed r.v) _ r.unit r.value_eq
  simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,map_C,show globalBase.subtype globalParam=(branch .evenUnramified)^2 from beta_square.symm]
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

end
end Proofs.Beal.SeventeenEvenGlobalLift
