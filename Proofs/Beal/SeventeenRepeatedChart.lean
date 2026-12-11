module

public import Proofs.Beal.SeventeenEvaluatedAddition
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Repeated moving additions enter the injectivity ball -/

@[expose] public section
namespace Proofs.Beal.SeventeenRepeatedChart

open PowerSeries SeventeenIntegratedAddition SeventeenOrdinaryPrimitives SeventeenSignedGoodPoint
open SeventeenMovingChart SeventeenIntegralTrace SeventeenReductionCharts SeventeenEvaluatedAddition
open Filter Topology
noncomputable section

variable {O : Type*} [CommRing O]

structure Input (O : Type*) [CommRing O] where
  s : O⟦X⟧
  center : constantCoeff s=0
  ne : s≠0

structure State {p : O} (F : Frame p) where
  pair : Pair (C p)
  center : Centered F pair

def origin {p : O} (F : Frame p) : State F := ⟨F.start,F.centered_start⟩

private theorem unit_ordinate {p q y : O} (D : Branch p q y) : IsUnit (2*y) := by
  have h := congrArg constantCoeff D.reciprocal
  simp only [map_mul,map_ofNat,map_one,D.center] at h
  exact isUnit_iff_exists_inv.mpr ⟨_,h⟩

theorem State.units {p : O} {F : Frame p} (P : State F) :
    IsUnit (2*constantCoeff P.pair.y₁) ∧ IsUnit (2*constantCoeff P.pair.y₂) := by
  rw [P.center.y₁,P.center.y₂]
  exact ⟨unit_ordinate F.first,unit_ordinate F.second⟩

def State.speed {p : O} {F : Frame p} (P : State F) : Speeds P.pair :=
  (speeds_exist P.pair P.units.1 P.units.2).some

structure Transition (K : Type*) [Field K] {p : O} {F : Frame p} (H : InfinityBranch p)
    (P Q : State F) (a : Input O) where
  S : O⟦X⟧
  center : SameCenter P.pair Q.pair
  one : constantCoeff S=1
  onCurve : S^2=quintic 1 (C p) 1 (a.s^2)
  inverse : S*H.density.subst a.s=1
  step : Step P.pair Q.pair a.s S
  primitive : ∀ i : O →+* K, diskSum F i Q.pair 0=diskSum F i P.pair 0-arc i (X^2*H.density) a.s ∧
      diskSum F i Q.pair 1=diskSum F i P.pair 1-arc i H.density a.s

variable (K : Type*) [Field K] [CharZero K] [IsDomain O] [CharZero O]

def advance {p : O} {F : Frame p} (H : InfinityBranch p) (P : State F) (a : Input O) :
    Σ Q : State F, Transition K H P Q a :=
  Classical.choice (by
    obtain ⟨Q,S,next,qc,ss,on,inv,⟨T⟩,ints⟩ := integrated_addition (K:=K) F H P.pair P.center a.s a.center a.ne
    exact ⟨⟨⟨Q,qc⟩,⟨S,next,ss,on,inv,T,ints⟩⟩⟩)

/-- Repeat the same finite list k times, always in the original two disks. -/
def repeatList {p : O} {F : Frame p} (H : InfinityBranch p) (l : List (Input O)) (k : ℕ) : State F :=
  (fun P => l.foldl (fun U a => (advance K H U a).1) P)^[k] (origin F)

/-- Any additive quantity with the verified one-step increment can be
read off after every repetition from its value at the origin. -/
theorem repeat_law {p : O} {F : Frame p} (H : InfinityBranch p) (l : List (Input O))
    {G : Type*} [AddCommGroup G] (v : State F → G) (gain : Input O → G)
    (law : ∀ U a, a∈l → v (advance K H U a).1=v U+gain a) (k : ℕ) :
    v (repeatList K (F:=F) H l k)=v (origin F)+k • (l.map gain).sum := by
  have list (L : List (Input O)) (P : State F) (sub : L⊆l) :
      v (L.foldl (fun U a => (advance K H U a).1) P)=v P+(L.map gain).sum := by
    induction L generalizing P with
    | nil => simp
    | cons a L ih =>
      have tail : L⊆l := fun b hb => sub (List.mem_cons_of_mem _ hb)
      rw [List.foldl_cons,List.map_cons,List.sum_cons,ih _ tail,law P a (sub List.mem_cons_self),add_assoc]
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList,Function.iterate_succ_apply',list _ _ (fun _ h => h)]
    change v (repeatList K H l k)+_=_
    rw [ih,add_assoc,succ_nsmul]

private def firstRow {p : O} {F : Frame p} (P : State F) := P.speed.a+P.speed.b
private def secondRow {p : O} {F : Frame p} (P : State F) :=
  P.pair.x₁*P.speed.a+P.pair.x₂*P.speed.b

omit [IsDomain O] [CharZero O] in
private theorem initial_speed {p : O} (F : Frame p) :
    (origin F).speed.a=0 ∧ (origin F).speed.b=0 := by
  have at_center (q y : O) (a : O⟦X⟧) (unit : IsUnit (2*y))
      (h : (2*C y)*a=derivative (C q)) : a=0 := by
    have u : IsUnit (2*C y) := by simpa only [map_mul,map_ofNat] using unit.map C
    apply u.mul_left_cancel
    rw [h,derivative_C,mul_zero]
  exact ⟨at_center _ _ _ (unit_ordinate F.first) (origin F).speed.left,
    at_center _ _ _ (unit_ordinate F.second) (origin F).speed.right⟩

/-- Both ordinary abscissa derivatives are divisible in the integral series
ring by the number of repetitions. The invertible determinant is the unit
difference of the two current abscissae. -/
theorem repeated_derivatives {p : O} {F : Frame p} (H : InfinityBranch p) (l : List (Input O)) (k : ℕ) :
    let P := (repeatList K (F:=F) H l k).pair
    (k:O⟦X⟧) ∣ derivative P.x₁ ∧ (k:O⟦X⟧) ∣ derivative P.x₂ := by
  let r (a : Input O) := -(a.s^2*derivative a.s*H.density.subst a.s)
  let w (a : Input O) := -(derivative a.s*H.density.subst a.s)
  have law (U : State F) (a : Input O) :
      firstRow (advance K H U a).1=firstRow U+r a ∧ secondRow (advance K H U a).1=secondRow U+w a := by
    let V := (advance K H U a).1
    let T := (advance K H U a).2
    simpa only [firstRow,secondRow,V,r,w,sub_eq_add_neg] using
      integral_transport T.step T.center a.center T.one T.onCurve a.ne U.units.1 U.units.2 T.inverse U.speed V.speed
  let P := repeatList K (F:=F) H l k
  have e := repeat_law K H l firstRow r (fun U a _ => (law U a).1) k
  have f := repeat_law K H l secondRow w (fun U a _ => (law U a).2) k
  have init := initial_speed F
  change firstRow P=_ at e
  change secondRow P=_ at f
  simp only [firstRow,secondRow,init.1,init.2,add_zero,mul_zero,zero_add,nsmul_eq_mul] at e f
  have h : (k:O⟦X⟧) ∣ (P.pair.x₁-P.pair.x₂)*P.speed.a := by
    refine ⟨(l.map w).sum-P.pair.x₂*(l.map r).sum,?_⟩
    linear_combination f-P.pair.x₂*e
  have ha : (k:O⟦X⟧) ∣ P.speed.a := by
    obtain ⟨v,hv⟩ := h
    let u := P.pair.sep.unit
    refine ⟨(↑u⁻¹:O⟦X⟧)*v,?_⟩
    apply P.pair.sep.mul_left_cancel
    calc _ = k*v := hv
         _ = (u:O⟦X⟧)*(k*((↑u⁻¹:O⟦X⟧)*v)) := by
           rw [show (u:O⟦X⟧)*(k*(↑u⁻¹*v))=k*v*((u:O⟦X⟧)*↑u⁻¹) by ring,u.mul_inv,mul_one]
  have hab : (k:O⟦X⟧) ∣ P.speed.a+P.speed.b := ⟨_,e⟩
  have hb : (k:O⟦X⟧) ∣ P.speed.b := by simpa only [add_sub_cancel_left] using dvd_sub hab ha
  change _ ∣ derivative P.pair.x₁ ∧ _ ∣ derivative P.pair.x₂
  rw [←P.speed.left,←P.speed.right]
  exact ⟨dvd_mul_of_dvd_right ha _,dvd_mul_of_dvd_right hb _⟩

section Estimates
variable {L : Type*} [NormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]

/-- Coefficientwise contraction of the derivatives suffices. Every displacement
has integral coefficients, giving the summable majorant ‖t‖ⁿ independent of m. -/
theorem shrinking (five : ‖(5:L)‖<1) (w : ℕ → (IntRing L)⟦X⟧)
    (center : ∀ m, constantCoeff (w m)=0) (div : ∀ m, (5:(IntRing L)⟦X⟧)^m ∣ derivative (w m))
    (t : L) (ht : ‖t‖<1) : Tendsto (fun m => evalDisk t ht (w m)) atTop (𝓝 0) := by
  have bound (n m : ℕ) : ‖inc (coeff (n+1) (w m))‖≤‖(5:L)‖^m*‖((n:L)+1)⁻¹‖ := by
    obtain ⟨g,hg⟩ := div m
    have eq := congrArg (coeff n) hg
    rw [coeff_derivative,show (5:(IntRing L)⟦X⟧)^m=C ((5:IntRing L)^m) by rw [map_pow,map_ofNat],coeff_C_mul] at eq
    have mapped := congrArg inc eq
    simp only [map_mul,map_add,map_pow,map_ofNat,map_natCast,map_one] at mapped
    have nz : (n:L)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have coeff_eq : inc (coeff (n+1) (w m))=(5:L)^m*inc (coeff n g)*((n:L)+1)⁻¹ :=
      by rw [←mapped,mul_assoc,mul_inv_cancel₀ nz,mul_one]
    rw [coeff_eq,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (show ‖inc (coeff n g)‖≤1 from (coeff n g).property)) (norm_nonneg _)
  let term (m n : ℕ) := inc (coeff n (w m))*t^n
  have pointwise (n : ℕ) : Tendsto (fun m => term m n) atTop (𝓝 0) := by
    cases n with
    | zero => simpa only [term,coeff_zero_eq_constantCoeff_apply,center,map_zero,zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:L)) atTop (𝓝 0))
    | succ n =>
      have small : Tendsto (fun m => inc (coeff (n+1) (w m))) atTop (𝓝 (0:L)) :=
        squeeze_zero_norm (bound n) (by
          simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) five).mul_const ‖((n:L)+1)⁻¹‖)
      simpa only [term,zero_mul] using small.mul_const (t^(n+1))
  have dom (m n : ℕ) : ‖term m n‖≤‖t‖^n := by
    rw [show term m n=inc (coeff n (w m))*t^n from rfl,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (show ‖inc (coeff n (w m))‖≤1 from (coeff n (w m)).property)
  have all := tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one (norm_nonneg t) ht)
    pointwise (Filter.Eventually.of_forall dom)
  simpa only [tsum_zero,term,←(disk_hasSum _ ht).tsum_eq] using all

/-- The pairs after 5^m repetitions of any fixed finite list return to
both exact center abscissae after numerical evaluation at any open-disk t. -/
theorem repeated_return {p : IntRing L} {F : Frame p} (H : InfinityBranch p)
    (l : List (Input (IntRing L))) (five : ‖(5:L)‖<1) (t : L) (ht : ‖t‖<1) :
    let P := fun m => (repeatList L (F:=F) H l (5^m)).pair
    Tendsto (fun m => evalDisk t ht (offset F.q₁ (P m).x₁)) atTop (𝓝 0) ∧
    Tendsto (fun m => evalDisk t ht (offset F.q₂ (P m).x₂)) atTop (𝓝 0) := by
  intro P
  have center (m : ℕ) := (repeatList L (F:=F) H l (5^m)).center
  have div (m : ℕ) := repeated_derivatives L (F:=F) H l (5^m)
  constructor
  · apply shrinking five _ _ _ t ht
    · intro m; simp only [offset,map_sub,constantCoeff_C,(center m).x₁,sub_self,P]
    · intro m; simpa only [offset,map_sub,derivative_C,sub_zero,Nat.cast_pow,Nat.cast_ofNat,P] using (div m).1
  · apply shrinking five _ _ _ t ht
    · intro m; simp only [offset,map_sub,constantCoeff_C,(center m).x₂,sub_self,P]
    · intro m; simpa only [offset,map_sub,derivative_C,sub_zero,Nat.cast_pow,Nat.cast_ofNat,P] using (div m).2

end Estimates

end
end Proofs.Beal.SeventeenRepeatedChart
