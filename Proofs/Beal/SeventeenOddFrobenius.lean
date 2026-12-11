module

public import Proofs.Beal.SeventeenOddDescent
import Mathlib.Tactic.NormNum.Prime

/-! # Frobenius traces at the forced good primes in the odd-base descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddFrobenius

open SeventeenOddDescent

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private instance : Fact (Nat.Prime 271) := ⟨by norm_num⟩

/-- Bit z records whether the nonzero residue z is a square. The tables
are verified against Euler's criterion below. -/
def squareMask (q : ℕ) : ℕ :=
  if q = 101 then 1550432784880709368503235994226 else if q = 271 then 535085064958530634767033622085250785900246216994172156630855133189881184858361782 else 0

theorem masks_correct :
    (∀ x : ZMod 101, (squareMask 101).testBit x.val = decide (x^50=1)) ∧
    (∀ x : ZMod 271, (squareMask 271).testBit x.val = decide (x^135=1)) := by
  constructor <;> decide +kernel

/-- For q=101 or 271 this is q+1 minus the number of points on y²=x⁵+d.
For each x the contribution is minus the quadratic character of x⁵+d. -/
def pointTrace (q d : ℕ) : ℤ :=
  (List.range q).foldl (fun (n : ℤ) x =>
    let z := (x^5+d) % q
    if z=0 then n else if (squareMask q).testBit z then n-1 else n+1) 0

/-- At a prime dividing u, the reduction has b=-a, c=0 and a nonzero.
Evaluating the cofactor gives the extra fifth-power constraint on a. -/
private theorem local_inputs {q : ℕ} [Fact (Nat.Prime q)] {a b c u v : ℤ}
    (hab : IsCoprime a b) (hu : a+b=u^5) (hc : c=u*v) (hq : (q:ℤ) ∣ u)
    (hv : SeventeenFactorDescent.cofactor (a^2+b^2) (a*b) = v^5) :
    (b:ZMod q) = -a ∧ (c:ZMod q)=0 ∧ (a:ZMod q) ≠ 0 ∧
      17*(a:ZMod q)^16=(v:ZMod q)^5 := by
  have hu0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq
  have hsum := congrArg (fun n : ℤ => (n:ZMod q)) hu
  push_cast at hsum
  rw [hu0,zero_pow (by decide : 5 ≠ 0)] at hsum
  have hb : (b:ZMod q) = -a := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have ha : (a:ZMod q) ≠ 0 := by
    intro hz
    obtain ⟨x,y,hxy⟩ := hab.map (Int.castRingHom (ZMod q))
    change x*(a:ZMod q)+y*(b:ZMod q)=1 at hxy
    simp [hb,hz] at hxy
  refine ⟨hb,by simp [hc,hu0],ha,?_⟩
  unfold SeventeenFactorDescent.cofactor at hv
  have h := congrArg (fun n : ℤ => (n:ZMod q)) hv
  push_cast at h
  rw [hb] at h
  linear_combination h

/-- With b=-a and c=0 the Frey quintic has constant term -4a¹⁷. -/
theorem reduced_quintic {F : Type*} [CommRing F] (a x : F) :
    x^5-5*0^2*x^3+5*0^4*x-2*(a^17-(-a)^17)=x^5-4*a^17 := by ring

def freyTrace (q : ℕ) [NeZero q] (a : ZMod q) : ℤ :=
  pointTrace q ((-4*a^17 : ZMod q).val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem test101 : ∀ a : ZMod 101, a ≠ 0 → (17*a^16)^21=17*a^16 →
    freyTrace 101 a = 9 ∨ freyTrace 101 a = -9 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem test271 : ∀ a : ZMod 271, a ≠ 0 → (17*a^16)^55=17*a^16 →
    freyTrace 271 a = 44 ∨ freyTrace 271 a = -44 := by decide +kernel

/-- The cofactor forces only two signed traces at each auxiliary prime. -/
theorem admissible_frey_traces {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    (freyTrace 101 a = 9 ∨ freyTrace 101 a = -9) ∧
    (freyTrace 271 a = 44 ∨ freyTrace 271 a = -44) := by
  obtain ⟨u,v,hu,hc,hd,hv⟩ := odd_sum_fifth hg he h17 hodd
  have hab := (SeventeenGlobalUnits.represented_factor hg he h17).1
  obtain ⟨_,_,ha1,h1⟩ := local_inputs (q := 101) hab hu hc ((by decide : (101:ℤ) ∣ 54742).trans hd) hv
  obtain ⟨_,_,ha2,h2⟩ := local_inputs (q := 271) hab hu hc ((by decide : (271:ℤ) ∣ 54742).trans hd) hv
  have t1 := test101 a ha1 (by rw [h1]; exact (show ∀ z : ZMod 101, (z^5)^21=z^5 by decide +kernel) v)
  have t2 := test271 a ha2 (by rw [h2]; exact (show ∀ z : ZMod 271, (z^5)^55=z^5 by decide +kernel) v)
  exact ⟨t1, t2⟩

/-- All admissible Frey traces and the three fixed comparison traces.
The same comparison Jacobian has to work at both primes. -/
theorem incompatible_traces {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    ¬ ∃ d ∈ ([4,16,64] : List ℕ),
      freyTrace 101 a % 17 = pointTrace 101 d % 17 ∧
      freyTrace 271 a % 17 = pointTrace 271 d % 17 := by
  obtain ⟨t1, t2⟩ := admissible_frey_traces hg he h17 hodd
  have ref : ([4,16,64] : List ℕ).map (fun d => (pointTrace 101 d,pointTrace 271 d)) =
      [(9,-1),(-11,29),(-31,-41)] := by decide +kernel
  rintro ⟨d,hd',hh1,hh2⟩
  have hh := List.mem_map_of_mem (f := fun d => (pointTrace 101 d,pointTrace 271 d)) hd'
  rw [ref] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hh
  rcases hh with h | h | h <;> rcases t1 with h1 | h1 <;> rcases t2 with h2 | h2 <;> omega

end Proofs.Beal.SeventeenOddFrobenius
