module

public import Proofs.Beal.SeventeenRepeatedChart
import Mathlib.Tactic

/-! # Equal primitive sums give a torsion difference of divisor classes -/

@[expose] public section
namespace Proofs.Beal.SeventeenGoodDiskTorsion

open PowerSeries SeventeenIntegratedAddition SeventeenOrdinaryPrimitives SeventeenSignedGoodPoint
open SeventeenMovingChart SeventeenReductionCharts SeventeenEvaluatedAddition SeventeenRepeatedChart
open SeventeenChartClassAddition SeventeenCurveDescent Filter Topology
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- The coordinate change to the original ideal class group. -/
structure Model (p : IntRing K) (d : K) where
  θ : K
  μ : K
  fourth : (inc p)^4=5
  square : μ^2=θ*inc p
  fifth : θ^5= -d
  nonzero : μ≠0

variable {p : IntRing K} {d : K} [IsDedekindDomain (Cover d)]

def Model.point (M : Model p d) (x y : K) (h : y^2=quintic 1 (inc p) x 1) :
    Additive (ClassGroup (Cover d)) :=
  Additive.ofMul (goodPoint _ M.θ M.μ d M.fourth M.square M.fifth x y h)

omit [CharZero K] in
theorem image_curve (e : (IntRing K)⟦X⟧ →+* K) (pe : e (C p)=inc p)
    {x y : (IntRing K)⟦X⟧} (h : y^2=quintic 1 (C p) x 1) :
    (e y)^2=quintic 1 (inc p) (e x) 1 := by
  simpa only [quintic,map_pow,map_mul,map_add,map_ofNat,map_one,pe] using congrArg e h

def pairClass {F : Frame p} (M : Model p d) (e : (IntRing K)⟦X⟧ →+* K)
    (pe : e (C p)=inc p) (U : State F) : Additive (ClassGroup (Cover d)) :=
  M.point (e U.pair.x₁) (e U.pair.y₁) (image_curve e pe U.pair.on₁)+
  M.point (e U.pair.x₂) (e U.pair.y₂) (image_curve e pe U.pair.on₂)

def poleY (H : InfinityBranch p) (e : (IntRing K)⟦X⟧ →+* K) (a : Input (IntRing K)) :=
  ((e a.s)^5*e (H.density.subst a.s))⁻¹

omit [CharZero K] in
private theorem pole_value (H : InfinityBranch p) (e : (IntRing K)⟦X⟧ →+* K)
    (a : Input (IntRing K)) (S : (IntRing K)⟦X⟧) (inv : S*H.density.subst a.s=1) :
    e S/(e a.s)^5=poleY H e a := by
  have v := congrArg e inv
  simp only [map_mul,map_one] at v
  have eq : (e (H.density.subst a.s))⁻¹=e S := inv_eq_of_mul_eq_one_right (by rwa [mul_comm])
  rw [poleY,mul_inv_rev,eq,div_eq_mul_inv]

omit [CharZero K] in
theorem pole_square (H : InfinityBranch p) (e : (IntRing K)⟦X⟧ →+* K)
    (pe : e (C p)=inc p) (a : Input (IntRing K)) (nz : e a.s≠0) :
    (poleY H e a)^2=quintic 1 (inc p) ((e a.s)⁻¹^2) 1 := by
  obtain ⟨S,_,on,inv⟩ := H.at_parameter a.s a.center
  rw [←pole_value H e a S inv,div_pow]
  have eq := congrArg e on
  simp only [quintic,map_pow,map_add,map_mul,map_one,map_ofNat,pe] at eq
  rw [eq]
  unfold quintic
  field_simp [nz]

/-- A zero evaluated parameter is the point at infinity. -/
def poleClass (M : Model p d) (H : InfinityBranch p) (e : (IntRing K)⟦X⟧ →+* K)
    (pe : e (C p)=inc p) (a : Input (IntRing K)) : Additive (ClassGroup (Cover d)) := by
  classical
  exact if nz : e a.s≠0 then M.point ((e a.s)⁻¹^2) (poleY H e a) (pole_square H e pe a nz) else 0

variable [IsDedekindDomain (Curve d)]

private theorem class_law {F : Frame p} (M : Model p d) (dn : d≠0) (H : InfinityBranch p)
    (U : State F) (a : Input (IntRing K)) (e : (IntRing K)⟦X⟧ →+* K)
    (pe : e (C p)=inc p) (nz : e a.s≠0) :
    pairClass M e pe (advance K H U a).1=pairClass M e pe U+poleClass M H e pe a := by
  let V := (advance K H U a).1
  let T := (advance K H U a).2
  have ex := T.step.fiber T.center a.center T.one T.onCurve U.units.1 U.units.2 e nz
  rw [pe] at ex
  obtain ⟨B⟩ := ex
  have h := class_transport dn M.θ M.μ M.fourth M.square M.fifth M.nonzero B
  have add := congrArg Additive.ofMul h
  simp only [nodes,values,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.tail_cons,Matrix.head_cons,neg_neg,pole_value H e a T.S T.inverse] at add
  rw [poleClass,dite_eq_left nz]
  exact add.symm

omit [IsDedekindDomain (Curve d)] [CharZero K] in
private theorem class_eq {F : Frame p} (M : Model p d) (e : (IntRing K)⟦X⟧ →+* K)
    (pe : e (C p)=inc p) (U V : State F)
    (h₁ : e U.pair.x₁=e V.pair.x₁) (h₂ : e U.pair.x₂=e V.pair.x₂) :
    pairClass M e pe U=pairClass M e pe V := by
  have ord {x v y z : (IntRing K)⟦X⟧} (hx : e x=e v) (old : y^2=quintic 1 (C p) x 1)
      (new : z^2=quintic 1 (C p) v 1) (cc : constantCoeff z=constantCoeff y)
      (unit : IsUnit (2*constantCoeff y)) : e y=e z := by
    have h := image_curve e pe old
    rw [hx,←image_curve e pe new] at h
    have sum : IsUnit (y+z) := isUnit_iff_constantCoeff.mpr (by rw [map_add,cc,←two_mul]; exact unit)
    have sn : e y+e z≠0 := by simpa only [map_add] using (sum.map e).ne_zero
    exact sub_eq_zero.mp (mul_right_cancel₀ sn (by rw [zero_mul]; linear_combination h))
  have k₁ := ord h₁ U.pair.on₁ V.pair.on₁ (V.center.y₁.trans U.center.y₁.symm) U.units.1
  have k₂ := ord h₂ U.pair.on₂ V.pair.on₂ (V.center.y₂.trans U.center.y₂.symm) U.units.2
  unfold pairClass
  congr 1 <;> congr 1

variable [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K]

def readings (p : IntRing K) (e : (IntRing K)⟦X⟧ →+* K) (a : Input (IntRing K)) : K × K :=
  (goodValue (inc p) 2 (e a.s),goodValue (inc p) 0 (e a.s))

private theorem measured_law {F : Frame p} (H : InfinityBranch p) (t : K) (ht : ‖t‖<1)
    (U : State F) (a : Input (IntRing K)) :
    let J := fun V : State F => (-(evaluatedSum F V.pair 0 t ht),-(evaluatedSum F V.pair 1 t ht))
    J (advance K H U a).1=J U+readings p (evalDisk t ht) a := by
  intro J
  let V := (advance K H U a).1
  let T := (advance K H U a).2
  have e := T.primitive inc
  have f := numerical_transfer F U.pair V.pair U.center V.center a.s _ a.center 0 e.1 t ht
  have g := numerical_transfer F U.pair V.pair U.center V.center a.s _ a.center 1 e.2 t ht
  rw [infinity_value] at f
  have e₀ := infinity_value H 0 ((evalDisk t ht) a.s)
  simp only [pow_zero,one_mul] at e₀
  rw [e₀] at g
  apply Prod.ext
  · change -evaluatedSum F V.pair 0 t ht=_
    simpa only [J,readings,Prod.fst_add,neg_sub,sub_eq_add_neg,neg_add,neg_neg,add_comm] using congrArg Neg.neg f
  · change -evaluatedSum F V.pair 1 t ht=_
    simpa only [J,readings,Prod.snd_add,neg_sub,sub_eq_add_neg,neg_add,neg_neg,add_comm] using congrArg Neg.neg g

/-- For two lists at the same evaluation parameter, agreement of both sums
of primitives forces a finite-order difference of their actual divisor sums. -/
theorem list_torsion {F : Frame p} (M : Model p d) (dn : d≠0) (H : InfinityBranch p)
    (inject : Set.InjOn (chart F.q₁ F.q₂ F.first.density F.second.density)
      {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4}) (five : ‖(5:K)‖<1) (t : K) (ht : ‖t‖<1)
    (l r : List (Input (IntRing K))) (nonzero : ∀ a∈l++r, evalDisk t ht a.s≠0)
    (agree : (l.map (readings p (evalDisk t ht))).sum=(r.map (readings p (evalDisk t ht))).sum) :
    IsOfFinAddOrder ((l.map (poleClass M H (evalDisk t ht) (eval_C p ht))).sum-
      (r.map (poleClass M H (evalDisk t ht) (eval_C p ht))).sum) := by
  let e := evalDisk t ht
  let pe : e (C p)=inc p := eval_C p ht
  let g := poleClass M H e pe
  let disp (V : State F) := (e (offset F.q₁ V.pair.x₁),e (offset F.q₂ V.pair.x₂))
  let J (V : State F) := (-evaluatedSum F V.pair 0 t ht,-evaluatedSum F V.pair 1 t ht)
  have near (L : List (Input (IntRing K))) : ∀ᶠ m : ℕ in atTop,
      disp (repeatList K (F:=F) H L (5^m))∈{u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4} := by
    obtain ⟨l₁,l₂⟩ := repeated_return (F:=F) H L five t ht
    have p₁ := Metric.tendsto_nhds.mp l₁ (1/4) (by norm_num)
    have p₂ := Metric.tendsto_nhds.mp l₂ (1/4) (by norm_num)
    filter_upwards [p₁,p₂] with m h₁ h₂
    exact ⟨(by simpa only [dist_zero_right] using h₁.le),(by simpa only [dist_zero_right] using h₂.le)⟩
  obtain ⟨m,ml,mr⟩ := ((near l).and (near r)).exists
  let k := 5^m
  let U := repeatList K (F:=F) H l k
  let V := repeatList K (F:=F) H r k
  have j (L : List (Input (IntRing K))) := repeat_law K H L J (readings p e)
    (fun A a _ => measured_law H t ht A a) k
  have eqJ : J U=J V := (j l).trans (agree ▸ (j r).symm)
  have chartJ (A : State F) : chart F.q₁ F.q₂ F.first.density F.second.density (disp A)= -J A := by
    simp only [chart,disp,J,evaluatedSum,moment,pow_zero,pow_one,one_mul,Prod.neg_mk,neg_neg,e]
  have eqD : disp U=disp V := inject ml mr ((chartJ U).trans ((congrArg Neg.neg eqJ).trans (chartJ V).symm))
  have h₁ := congrArg Prod.fst eqD
  have h₂ := congrArg Prod.snd eqD
  simp only [disp,offset,map_sub,sub_left_inj] at h₁ h₂
  have common := class_eq M e pe U V h₁ h₂
  have action (L : List (Input (IntRing K))) (sub : L⊆l++r) :=
    repeat_law K (F:=F) H L (pairClass M e pe) g (fun A a ha => class_law M dn H A a e pe (nonzero a (sub ha))) k
  have left := action l (fun a ha => List.mem_append_left r ha)
  have right := action r (fun a ha => List.mem_append_right l ha)
  have cancel : k • (l.map g).sum=k • (r.map g).sum := add_left_cancel (left.symm.trans (common.trans right))
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨k,by positivity,nsmul_sub .. |>.trans (sub_eq_zero.mpr cancel)⟩

end
end Proofs.Beal.SeventeenGoodDiskTorsion
