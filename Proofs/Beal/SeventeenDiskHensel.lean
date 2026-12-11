module

public import Proofs.Beal.SeventeenOcticSamples
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The two primitive coordinates generate a neighborhood by moving two disk points -/

@[expose] public section
namespace Proofs.Beal.SeventeenDiskHensel

open PowerSeries SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenDiskPrimitives
open SeventeenOcticPrimitives
open scoped Topology
noncomputable section

local instance : Field (κ five) := Ideal.Quotient.field five

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem ring_complete : IsAdicComplete maximalIdeal R := by
  have eq : five.map (ι five)=maximalIdeal := by
    calc
      _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
      _ = _ := by rw [Set.image_singleton,map_ofNat]; rfl
  rw [←eq]
  exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing

private theorem sum_value {G : R⟦X⟧} {r : ℕ} (P : IntegratedDifferential G r) (x : R) :
    HasSum (fun j => P.term j*x^(j+r+1)) (P.value 0 x) := by
  let : CompleteSpace R := ((IsAdic.isAdicComplete_iff (I:=maximalIdeal) rfl).mp ring_complete).1
  have adic : ∀ U ∈ 𝓝 (0:R), ∃ n : ℕ, ∀ a : R, 5^n ∣ a → a∈U := by
    intro U hu
    obtain ⟨n,_,hn⟩ := maximalIdeal.hasBasis_nhds_zero_adic.mem_iff.mp hu
    exact ⟨n,fun a ha => hn (by simpa [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha)⟩
  simpa only [Nat.zero_mul,pow_zero,mul_one] using P.hasSum_value adic 0 x

private theorem sum_dvd (n : ℕ) (f : ℕ → R) {y : R} (hy : HasSum f y)
    (term : ∀ j, (5:R)^n ∣ f j) : (5:R)^n ∣ y := by
  let I := maximalIdeal^n
  have nh : (I : Set R) ∈ 𝓝 0 := maximalIdeal.hasBasis_nhds_zero_adic.mem_of_mem (i:=n) trivial
  have cl := I.toAddSubgroup.isClosed_of_isOpen (I.toAddSubgroup.isOpen_of_mem_nhds nh)
  have mem : y ∈ I := hy.mem (s:=I) cl (fun j => by
    simpa only [I,maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using term j)
  simpa only [I,maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using mem

theorem reduction_inverse (S G : R⟦X⟧) (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C origin*X^2)^5 + C (curveConstant five)*X^10) :
    map residue G = 1 := by
  let : CharP (κ five)⟦X⟧ 5 := charP_of_injective_ringHom (C : κ five →+* (κ five)⟦X⟧).injective 5
  have cc := (residue_zero_iff _).mpr origin_congruence
  rw [map_add,map_pow] at cc
  have ring5 : (map residue S)^2 = 1 := by
    rw [← map_pow, square, map_add,map_pow,map_add,map_one,map_mul,map_C,map_pow,map_X,map_mul,map_C,map_pow,map_X,
      add_pow_char _ _ 5,one_pow,mul_pow,←map_pow]
    have deg : ((X : (κ five)⟦X⟧)^2)^5=X^10 := by ring
    rw [deg]
    have ce := congrArg (C : κ five →+* (κ five)⟦X⟧) cc
    rw [map_add,map_zero] at ce
    linear_combination (X:(κ five)⟦X⟧)^10 * ce
  have root : map residue S = 1 := by
    rcases sq_eq_one_iff.mp ring5 with pos | neg
    · exact pos
    · have falseEq := congrArg (coeff 0) neg
      rw [coeff_map,coeff_zero_eq_constantCoeff_apply,s0,map_one,map_neg,coeff_one] at falseEq
      have neq : (1:κ five) ≠ -1 := by
        intro eq
        have two : (2:κ five)=0 := by linear_combination eq
        exact (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff (κ five) 5 2).mp two)
      exact (neq (by simpa using falseEq)).elim
  have p := congrArg (map residue) inv
  simpa only [map_mul,root,one_mul,map_one] using p

/-- All Taylor remainders starting at a multiple of five have one additional
power of five. The reduced differential has the single monomial X^r. -/
theorem increment {G : R⟦X⟧} {r : ℕ} (P : IntegratedDifferential G r) (red : map residue G=1)
    (x h : R) (n : ℕ) (hn : 1 ≤ n) :
    (5:R)^(n+1) ∣ P.value 0 (x+5^n*h) - P.value 0 x - 5^n*h*x^r := by
  classical
  let δ := (5:R)^n * h
  let main (j : ℕ) : R := if j=0 then δ*x^r else 0
  have singleton : HasSum main (δ*x^r) := by
    simpa [main] using (hasSum_ite_eq 0 (δ*x^r) : HasSum _ _)
  apply sum_dvd _ _ (((sum_value P (x+δ)).sub (sum_value P x)).sub singleton)
  intro j
  let N := j+r+1
  have square : (5:R)^(n+1) ∣ δ^2 := by
    dsimp [δ]; rw [mul_pow,←pow_mul]; exact (pow_dvd_pow _ (by omega : n+1 ≤ n*2)).trans (dvd_mul_right _ _)
  have taylor := square.trans (sq_dvd_add_pow_sub_sub δ x N)
  obtain ⟨b,hb⟩ := taylor
  have coeff : (5:R) ∣ PowerSeries.coeff j G - (if j=0 then 1 else 0) := by
    apply (residue_zero_iff _).mp
    have v := congrArg (PowerSeries.coeff j) red
    rw [coeff_map,coeff_one] at v
    split_ifs with hj <;> simp_all
  obtain ⟨c,hc⟩ := coeff
  have rel := P.relation j
  change (N:R)*P.term j = _ at rel
  have derivative_term : δ*x^(N-1)*(if j=0 then (1:R) else 0) = main j := by
    by_cases hj : j=0 <;> simp [main,N,hj]
  change (5:R)^(n+1) ∣ P.term j*(x+δ)^N - P.term j*x^N - main j
  rw [←derivative_term]
  use P.term j*b + h*x^(N-1)*c
  have e := congrArg (fun z : R => δ*x^(N-1)*z) hc
  rw [←rel] at e
  dsimp only [δ] at *
  rw [pow_succ (5:R) n] at hb ⊢
  linear_combination P.term j*hb + e

private theorem increment_at {G : R⟦X⟧} {r : ℕ} (P : IntegratedDifferential G r)
    (red : map residue G=1) (x h slope : R) (hs : 5 ∣ x^r-slope) (n : ℕ) (hn : 1≤n) :
    (5:R)^(n+1) ∣ P.value 0 (x+5^n*h) - P.value 0 x - 5^n*h*slope := by
  obtain ⟨b,hb⟩ := increment P red x h n hn
  obtain ⟨c,hc⟩ := hs
  use b+h*c
  rw [pow_succ] at hb ⊢
  linear_combination hb + 5^n*h*hc

/-- The two coordinates of the primitive, varied at 0 and 1. -/
def move {G : R⟦X⟧} (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0)
    (z : R × R) : R × R :=
  let coord (x:R) := (A.value 0 x, L.value 0 x)
  coord (z.2-z.1) + coord (1+z.1) - coord 0 - coord 1

private theorem pair_dvd (n : ℕ) (v : R × R) :
    (5:R × R)^n ∣ v ↔ (5:R)^n ∣ v.1 ∧ (5:R)^n ∣ v.2 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.1, rfl⟩,⟨w.2, rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha hb⟩

private theorem move_increment {G : R⟦X⟧} (A : IntegratedDifferential G 2)
    (L : IntegratedDifferential G 0) (red : map residue G=1)
    {z : R × R} (hz : (5:R × R) ∣ z) (q : R × R) (n : ℕ) (hn : 1≤n) :
    (5:R × R)^(n+1) ∣ move A L (z+5^n*q) - move A L z - 5^n*q := by
  obtain ⟨w,rfl⟩ := hz
  let x := 5*w.2-5*w.1
  let y := 1+5*w.1
  have sx : 5 ∣ x^2-0 := ⟨(w.2-w.1)*x,by dsimp [x]; ring⟩
  have sy : 5 ∣ y^2-1 := ⟨w.1*(2+5*w.1), by dsimp [y]; ring⟩
  have first := dvd_add (increment_at A red x (q.2-q.1) 0 sx n hn)
    (increment_at A red y q.1 1 sy n hn)
  have second := dvd_add (increment_at L red x (q.2-q.1) 1 (by simp) n hn)
    (increment_at L red y q.1 1 (by simp) n hn)
  have hx : 5*w.2+5^n*q.2-(5*w.1+5^n*q.1) = x+5^n*(q.2-q.1) := by dsimp [x]; ring
  have hy : 1+(5*w.1+5^n*q.1)=y+5^n*q.1 := by dsimp [y]; ring
  apply (pair_dvd _ _).mpr
  constructor
  · convert first using 1
    dsimp [move]
    rw [hx,hy]
    dsimp [x,y]
    ring
  · convert second using 1
    dsimp [move]
    rw [hx,hy]
    dsimp [x,y]
    ring

private theorem smod_dvd (x y : R) (n : ℕ) :
    (x ≡ y [SMOD (maximalIdeal^n • ⊤ : Submodule R R)]) ↔ (5:R)^n ∣ x-y := by
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,maximalIdeal,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

private theorem complete_sequence (x : ℕ → R)
    (step : ∀ n, (5:R)^(n+1) ∣ x (n+1)-x n) :
    ∃ w, ∀ n, (5:R)^n ∣ w-x n := by
  let := ring_complete
  apply Exists.imp (p:=fun w => ∀ n, x n ≡ w [SMOD (maximalIdeal^n • ⊤ : Submodule R R)])
  · intro w hw n
    exact (smod_dvd _ _ _).mp (hw n).symm
  apply IsPrecomplete.prec' (I:=maximalIdeal)
  intro m k hmk
  apply SModEq.symm
  apply (smod_dvd _ _ _).mpr
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [show x (k+1)-x m=(x (k+1)-x k)+(x k-x m) by abel]
    exact dvd_add ((pow_dvd_pow _ (by omega : m≤k+1)).trans (step k)) ih

private theorem pair_limit (x : ℕ → R × R)
    (step : ∀ n, (5:R × R)^(n+1) ∣ x (n+1)-x n) :
    ∃ w, ∀ n, (5:R × R)^n ∣ w-x n := by
  obtain ⟨a,ha⟩ := complete_sequence (fun n => (x n).1) (fun n => ((pair_dvd _ _).mp (step n)).1)
  obtain ⟨b,hb⟩ := complete_sequence (fun n => (x n).2) (fun n => ((pair_dvd _ _).mp (step n)).2)
  exact ⟨(a,b),fun n => (pair_dvd _ _).mpr ⟨ha n,hb n⟩⟩

private theorem pair_eq_zero {z : R × R} (hz : ∀ n : ℕ, (5:R × R)^n ∣ z) : z=0 := by
  let := ring_complete
  apply Prod.ext <;> apply IsHausdorff.haus' (I:=maximalIdeal) <;> intro n <;> apply (smod_dvd _ _ _).mpr
  · simpa only [sub_zero] using ((pair_dvd _ _).mp (hz n)).1
  · simpa only [sub_zero] using ((pair_dvd _ _).mp (hz n)).2

private theorem lift_target (F : R × R → R × R) (zero : F 0=0)
    (taylor : ∀ z : R × R, 5 ∣ z → ∀ (q : R × R) (n : ℕ), 1≤n →
      (5:R × R)^(n+1) ∣ F (z+5^n*q) - F z - 5^n*q)
    (target : R × R) (ht : 5 ∣ target) : ∃ z : R × R, 5 ∣ z ∧ F z=target := by
  classical
  let State (n : ℕ) := {z : R × R // 5 ∣ z ∧ (5:R × R)^(n+1) ∣ target - F z}
  have advance (n : ℕ) (z : State n) :
      ∃ w : State (n+1), (5:R × R)^(n+1) ∣ w.val-z.val := by
    obtain ⟨q,hq⟩ := z.property.2
    let step := (5:R × R)^(n+1)*q
    have hs : 5 ∣ step := (dvd_pow_self _ (by omega : n+1≠0)).trans (dvd_mul_right _ _)
    have err := taylor z.val z.property.1 q (n+1) (by omega)
    have changeSign : target-F (z.val+step) = -(F (z.val+step)-F z.val-step) := by
      dsimp [step]
      linear_combination hq
    exact ⟨⟨z.val+step,dvd_add z.property.1 hs,by rw [changeSign]; exact dvd_neg.mpr err⟩,
      by simpa only [add_sub_cancel_left] using dvd_mul_right ((5:R × R)^(n+1)) q⟩
  let states : (n : ℕ) → State n := fun n =>
    Nat.rec (motive:=State) ⟨0,dvd_zero _,by simpa [zero] using ht⟩
      (fun k z => (advance k z).choose) n
  let x (n : ℕ) := (states n).val
  obtain ⟨w,hw⟩ := pair_limit x (fun n => (advance n (states n)).choose_spec)
  have wdiv : (5:R × R) ∣ w := by
    have h : (5:R × R) ∣ w-x 1 := by simpa only [pow_one] using hw 1
    simpa only [x,sub_add_cancel] using dvd_add h (states 1).property.1
  refine ⟨w,wdiv,sub_eq_zero.mp (pair_eq_zero ?_)⟩
  intro n
  cases n with
  | zero => simp
  | succ k =>
    let n := k+1
    obtain ⟨q,hq⟩ := hw n
    have wq : w=x n+5^n*q := by rw [←hq]; abel
    have t := taylor (x n) (states n).property.1 q n (by dsimp [n]; omega)
    rw [←wq] at t
    have low := pow_dvd_pow (5:R × R) (Nat.le_succ n)
    have localDiff := dvd_add (low.trans t) (dvd_mul_right ((5:R × R)^n) q)
    rw [sub_add_cancel] at localDiff
    have residual := low.trans (states n).property.2
    exact (by simpa only [x,sub_sub_sub_cancel_right] using dvd_sub localDiff residual :
      (5:R × R)^n ∣ F w-target)

/-- Every pair of multiples of five is the exact difference of two pairs of
disk integrals at points reducing to 0 and 1. -/
theorem covers_first_lattice {S G : R⟦X⟧} (A : IntegratedDifferential G 2)
    (L : IntegratedDifferential G 0) (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C origin*X^2)^5 + C (curveConstant five)*X^10)
    (target : R × R) (ht : 5 ∣ target) :
    ∃ z : R × R, 5 ∣ z ∧ move A L z=target := by
  apply lift_target (move A L) _ (fun _ hz => move_increment A L (reduction_inverse S G s0 inv square) hz) target ht
  simp [move]

open SeventeenOcticSamples

/-- Sixteen sample values account for the first digit, and two moving points
give the entire remaining pair in one exact equality. -/
theorem exact_primitive_representation :
    ∃ (S G : R⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      ∀ target : R × R, ∃ (c : Fin 16 → ℕ) (z : R × R), 5 ∣ z ∧
        target=(∑ i, c i • (A.value 0 (sample traceLift i), L.value 0 (sample traceLift i)))+
          move A L z := by
  obtain ⟨S,G,A,L,s0,inv,square,approx⟩ := primitive_approximation
  refine ⟨S,G,A,L,s0,inv,square,fun target => ?_⟩
  obtain ⟨c,e,he⟩ := approx target 1
  obtain ⟨z,hz,hm⟩ := covers_first_lattice A L s0 inv square (5*e) (dvd_mul_right _ _)
  exact ⟨c,z,hz,by simpa only [hm,pow_one,nsmul_eq_mul,Nat.cast_ofNat] using he⟩

end
end Proofs.Beal.SeventeenDiskHensel
