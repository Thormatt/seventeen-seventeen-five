module

public import Proofs.Beal.SeventeenGoodDiskTorsion
import Mathlib.Tactic

/-! # Finite lists of signed points at arbitrary parameters of the open disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenGoodDiskPoints

open PowerSeries SeventeenIntegratedAddition SeventeenSignedGoodPoint SeventeenOrdinaryPrimitives
open SeventeenGoodDiskTorsion SeventeenRepeatedChart SeventeenEvaluatedAddition SeventeenCurveDescent
open SeventeenAbelDiskPullback SeventeenDiskEvaluation SeventeenReductionCharts
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [IsUltrametricDist K] in
private theorem common_bound (L : List K) (five : ‖(5:K)‖<1) (small : ∀ x∈L, ‖x‖<1) :
    ∃ t : K, t≠0 ∧ ‖t‖<1 ∧ ∀ x∈L, ‖x‖≤‖t‖ := by
  induction L with
  | nil => exact ⟨5,by norm_num,five,by simp⟩
  | cons x L ih =>
    obtain ⟨t,tn,ts,b⟩ := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    by_cases hx : ‖x‖≤‖t‖
    · exact ⟨t,tn,ts,by simpa only [List.forall_mem_cons] using And.intro hx b⟩
    · have lt := lt_of_not_ge hx
      have nz : x≠0 := norm_pos_iff.mp ((norm_nonneg t).trans_lt lt)
      exact ⟨x,nz,small x List.mem_cons_self,by
        rw [List.forall_mem_cons]
        exact ⟨le_rfl,fun y hy => (b y hy).trans lt.le⟩⟩

private def linearInput (c : IntRing K) (nz : c≠0) : Input (IntRing K) where
  s := C c * X
  center := by simp
  ne := mul_ne_zero (fun h => nz (by simpa using congrArg constantCoeff h)) X_ne_zero

private def scaled (t x : K) : Input (IntRing K) := by
  classical
  exact if h : x≠0 ∧ t≠0 ∧ ‖x‖≤‖t‖ then
    let c : IntRing K := ⟨x/t,by
      change ‖x/t‖≤1
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr h.2.1)).mpr h.2.2⟩
    linearInput c (fun e => div_ne_zero h.1 h.2.1 (congrArg inc e))
  else linearInput 1 one_ne_zero

variable [CompleteSpace K]

omit [CharZero K] in
private theorem eval_linear (A : (IntRing K)⟦X⟧) (c : IntRing K) (t : K) (ht : ‖t‖<1) :
    evalDisk t ht (A.subst (C c*X)) = seriesValue (map inc A) (inc c*t) := by
  rw [←smul_eq_C_mul,←rescale_eq_subst]
  apply tsum_congr
  intro n
  simp only [coeff_rescale,map_mul,map_pow,coeff_map,mul_pow]
  ring

/-- The sign is the unit branch of the reciprocal at infinity. -/
def ordinate (p : IntRing K) (x : K) := (x^5*seriesValue (goodReciprocal 1 (inc p)) x)⁻¹

private theorem scaled_spec {p : IntRing K} (H : InfinityBranch p) (t x : K) (ht : ‖t‖<1)
    (nz : x≠0) (tn : t≠0) (b : ‖x‖≤‖t‖) :
    evalDisk t ht (scaled t x).s=x ∧ poleY H (evalDisk t ht) (scaled t x)=ordinate p x := by
  classical
  unfold scaled
  rw [dite_eq_left ⟨nz,tn,b⟩]
  dsimp only [linearInput,poleY]
  rw [map_mul,eval_C,eval_X,eval_linear,H.map_density]
  change x/t*t=x ∧ ((x/t*t)^5*seriesValue _ (x/t*t))⁻¹=_
  rw [div_mul_cancel₀ _ tn]
  exact ⟨rfl,rfl⟩

variable [NormedAlgebra ℚ_[5] K] [IsAlgClosed K]
variable {p : IntRing K} {d : K} [IsDedekindDomain (Cover d)] [IsDedekindDomain (Curve d)]

/-- The two lists may have different parameters, repetitions and lengths.
Only the signed affine representatives in their union need to be supplied. -/
theorem points_torsion {F : Frame p} (M : Model p d) (dn : d≠0) (H : InfinityBranch p)
    (inject : Set.InjOn (chart F.q₁ F.q₂ F.first.density F.second.density)
      {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4}) (five : ‖(5:K)‖<1)
    {α : Type*} (l r : List α) (v : α → K) (tag : α → Additive (ClassGroup (Cover d)))
    (signed : ∀ a∈l++r, v a≠0 ∧ ‖v a‖<1 ∧
      ∃ h, tag a=M.point ((v a)⁻¹^2) (ordinate p (v a)) h)
    (agree : let read := fun a => (goodValue (inc p) 2 (v a),goodValue (inc p) 0 (v a))
      (l.map read).sum=(r.map read).sum) : IsOfFinAddOrder ((l.map tag).sum-(r.map tag).sum) := by
  obtain ⟨t,tn,ht,bound⟩ := common_bound ((l++r).map v) five (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (signed a ha).2.1)
  let g := fun a => scaled t (v a)
  let e := evalDisk t ht
  have spec (a) (ha : a∈l++r) := scaled_spec H t (v a) ht (signed a ha).1 tn (bound _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have nonzero (A) (ha : A∈l.map g++r.map g) : e A.s≠0 := by
    rw [←List.map_append] at ha
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp ha
    exact (spec a mem).1 ▸ (signed a mem).1
  have reads (L : List α) (sub : L⊆l++r) : (L.map g).map (readings p e)=
      L.map (fun a => (goodValue (inc p) 2 (v a),goodValue (inc p) 0 (v a))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_apply,readings,g,e,(spec a (sub ha)).1]
  have classes (L : List α) (sub : L⊆l++r) :
      (L.map g).map (poleClass M H e (eval_C p ht))=L.map tag := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    have mem := sub ha
    obtain ⟨nz,_,h,rep⟩ := signed a mem
    obtain ⟨val,ord⟩ := spec a mem
    have nz' : e (g a).s≠0 := val ▸ nz
    simp only [Function.comp_apply,poleClass,dite_eq_left nz',rep]
    congr 1
    · rw [val]
  have left : l⊆l++r := fun _ ha => List.mem_append_left r ha
  have right : r⊆l++r := fun _ ha => List.mem_append_right l ha
  have tors := list_torsion M dn H inject five t ht (l.map g) (r.map g) nonzero
    (by rw [reads l left,reads r right]; exact agree)
  rw [←classes l left,←classes r right]
  exact tors

end
end Proofs.Beal.SeventeenGoodDiskPoints
