module

public import Proofs.Beal.SeventeenRamifiedDescent
public import Proofs.Beal.SeventeenOddFrobenius
import Mathlib.Tactic.NormNum.Prime

/-! # The unit class and comparison curve in the ramified odd-base branch -/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedSieve

open NumberField SeventeenTraceField SeventeenReduction SeventeenGlobalUnits
open SeventeenUnitSieve SeventeenSplitClasses SeventeenRamifiedDescent SeventeenEvenDescent

private noncomputable abbrev t : O := integralTrace
private noncomputable abbrev δ : O := 2-t

/-- The eighth power of the uniformizer is 17 times a unit. -/
private theorem eighth : ∃ u : Oˣ, δ^8 = 17*(u:O) := by
  let d : O := t-2
  let h := d^6+7*d^5+26*d^4+55*d^3+66*d^2+42*d+12
  let A := -(d*h+1)
  have he : δ^8=17*A := by
    have ht := trace_is_root
    unfold traceRelation at ht
    dsimp [A,h,d,δ,t]
    linear_combination ht
  have hc : IsCoprime A δ := by
    refine ⟨-1,h,?_⟩
    dsimp [A,d,δ]
    ring
  have hu := (hc.pow_right (n := 8)).isUnit_of_dvd (show A ∣ δ^8 from ⟨17, by rw [he,mul_comm]⟩)
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,hu ▸ he⟩

private noncomputable abbrev unitWord (e : Word) : Oˣ := ∏ i, explicitUnit i ^ (e i).val
private noncomputable abbrev raw (a b : ℤ) : O := (a:O)^2+(b:O)^2+t*(a*b)

private theorem scaled_twist {a b : ℤ} {e : Word} {w : O}
    (hn : raw a b = δ*((unitWord e : Oˣ) * (w^5:O))) :
    ∃ (f : Word) (z : O), 17^8*raw a b =
      (∏ i, circular t i ^ (f i).val)*z^5 := by
  obtain ⟨u,hu⟩ := eighth
  have h17 : (17:O) = (↑u⁻¹:O)*δ^8 := by
    rw [hu, mul_left_comm, Units.inv_mul, mul_one]
  have hs : (17:O)^8*δ = (↑(u⁻¹^8):O)*(δ^13)^5 := by rw [h17,Units.val_pow_eq_pow_val]; ring
  obtain ⟨f,y,hy⟩ := unit_representatives (u⁻¹^8*unitWord e)
  have hy' := congrArg (fun v : Oˣ => (v:O)) hy
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_prod,coe_explicitUnit] at hy'
  refine ⟨f,(y:O)*δ^13*w,?_⟩
  calc
    _ = ((↑u⁻¹:O)^8*(unitWord e : O))*((δ^13)^5*w^5) := by
      rw [hn,← mul_assoc,hs,Units.val_pow_eq_pow_val]; ring
    _ = _ := by
      simp only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,coe_explicitUnit]
      rw [hy']
      ring

private theorem specialized_word {R : Type*} [Field R] (x : R)
    (hx : traceRelation x=0) (e : Word) :
    specialize x hx (∏ i, circular t i ^ (e i).val) = ∏ i, circular x i ^ (e i).val := by
  let f := specialize x hx
  change f _ = _
  have h (i : Fin 7) : f (circular t i) = circular x i :=
    (map_circular f.toRingHom t i).trans (by
      rw [AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
      exact congrArg (fun v : R => circular v i) (specialize_trace x _))
  simp only [map_prod,map_pow,h]

private theorem nonzero_residues {R : Type*} [Field R] {a b : ℤ} (hab : IsCoprime a b)
    (hb : (b:R)=0) : (a:R) ≠ 0 := by
  intro ha
  obtain ⟨x,y,h⟩ := hab.map (Int.castRingHom R)
  change x*(a:R)+y*(b:R)=1 at h
  simp [ha,hb] at h

private theorem scaled_admissible {R : Type*} [Field R] (T : Fin 8 → R)
    (ht : ∀ j, traceRelation (T j)=0) (h17 : (17:R) ≠ 0) {a b : ℤ} (hab : IsCoprime a b)
    {e : Word} {w : O} (hw : 17^8*raw a b=(∏ i,circular t i ^ (e i).val)*w^5) :
    Admissible T ((a:R)/b) e := by
  have eq (j) := congrArg (specialize (T j) (ht j)) hw
  simp only [raw,map_mul,map_pow,map_ofNat,map_add,map_intCast,specialized_word,
    t,specialize_trace] at eq
  by_cases hb : (b:R)=0
  · have ha := nonzero_residues hab hb
    refine ⟨(17^8*(a:R)^2)⁻¹,fun j => ⟨specialize (T j) (ht j) w,?_⟩⟩
    rw [mul_assoc,← eq j]
    simp [quad,hb]
    field_simp [h17,ha]
  · refine ⟨(17^8*(b:R)^2)⁻¹,fun j => ⟨specialize (T j) (ht j) w,?_⟩⟩
    rw [mul_assoc,← eq j]
    unfold quad
    field_simp
    ring

private theorem equal_bases_impossible {a b c u : ℤ}
    (hu : a+b=17^4*u^5) (he : a^17+b^17=c^5) (h : (a:F)/b=1) : False := by
  have hb : (b:F) ≠ 0 := by rintro hz; simp [hz] at h
  have ha : (a:F)=(b:F) := by simpa using (div_eq_iff hb).mp h
  have hs := congrArg (fun x : ℤ => (x:F)) hu
  have hc := congrArg (fun x : ℤ => (x:F)) he
  push_cast at hs hc
  rw [ha] at hs hc
  let ok (x : F) : Prop := x^20=0 ∨ x^20=1
  have fifth : ∀ x : F, ok (x^5) := by decide +kernel
  have test : ∀ x : F, x ≠ 0 → ok ((x+x)/17^4) → ¬ ok (x^17+x^17) := by decide +kernel
  have hs' : ((b:F)+b)/17^4=(u:F)^5 := by
    apply (div_eq_iff (by decide : (17:F)^4 ≠ 0)).mpr
    rw [hs,show (83521:F)=17^4 by decide,mul_comm]
  exact test b hb (hs' ▸ fifth _) (hc ▸ fifth _)

private theorem forced_sum {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b)
    {e : Word} {w : O} (hw : 17^8*raw a b=(∏ i,circular t i ^ (e i).val)*w^5) :
    (27371:ℤ) ∣ a+b := by
  have hab := SeventeenFactorDescent.coprime_inputs hg he
  obtain ⟨u,v,hu,_,_,_⟩ := integer_descent hg he hs
  have h := three_classes ((a:F)/b) ((a:G)/b) e
    (scaled_admissible trace trace_roots (by decide) hab hw)
    (scaled_admissible trace271 trace271_roots (by decide) hab hw)
  rcases h with ⟨rfl,_,_⟩ | ⟨_,h1,_⟩ | ⟨_,h1,h2⟩
  · have ho : ¬ (2:ℤ) ∣ (17^4*a)*(17^4*b) := by
      have h2 : Prime (2:ℤ) := by norm_num
      rw [show (17:ℤ)^4*a*(17^4*b)=17^8*(a*b) by ring]
      exact fun hd => (h2.dvd_mul.mp hd).elim (by decide : ¬ (2:ℤ) ∣ 17^8) hodd
    apply (odd_not_fifth ho w _).elim
    simp only [Pi.zero_apply,ZMod.val_zero,pow_zero,Finset.prod_const_one,one_mul] at hw
    push_cast
    dsimp [raw] at hw
    linear_combination hw
  · exact (equal_bases_impossible hu he h1).elim
  · have opp {R : Type} [Field R] {x y : R} (h : x/y= -1) : x+y=0 := by
      have hy : y ≠ 0 := by rintro rfl; simp at h
      exact eq_neg_iff_add_eq_zero.mp (by simpa using (div_eq_iff hy).mp h)
    exact (show IsCoprime (101:ℤ) 271 by decide).mul_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 101).mp (by simpa using opp h1))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 271).mp (by simpa using opp h2))

/-- The scaled factor and the three projective alternatives hold at both
parities. The multiplier is 17 to the eighth power. -/
theorem scaled_factor_classes {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) :
    ∃ (e : Word) (w : O), 17^8*((a:O)^2+(b:O)^2+integralTrace*(a*b)) =
      (∏ i,circular integralTrace i ^ (e i).val)*w^5 ∧
      ((e = 0 ∧ (a:F)/b=0 ∧ (a:G)/b=0) ∨
       (e = doubleFirst ∧ (a:F)/b=1 ∧ (a:G)/b=1) ∨
       (e = fun _ => 1) ∧ (a:F)/b= -1 ∧ (a:G)/b= -1) := by
  obtain ⟨g,e,w,hg',hw⟩ := represented_normalized_factor hg he hs
  have hn : raw a b=δ*((unitWord e:Oˣ)*(w^5:O)) := by
    simpa only [raw,δ,t,unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,coe_explicitUnit]
      using hg'.trans (congrArg ((2-t)*·) hw)
  obtain ⟨f,z,hz⟩ := scaled_twist hn
  have hab := SeventeenFactorDescent.coprime_inputs hg he
  exact ⟨f,z,hz,three_classes _ _ f
    (scaled_admissible trace trace_roots (by decide) hab hz)
    (scaled_admissible trace271 trace271_roots (by decide) hab hz)⟩

/-- For odd bases in the ramified branch both auxiliary primes divide the
sum, and the globally normalized real quadratic factor is an exact fifth power. -/
theorem untwisted {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    (27371:ℤ) ∣ a+b ∧ ∃ w : O, (a:O)^2+(b:O)^2+integralTrace*(a*b) =
      (2-integralTrace)*w^5 := by
  obtain ⟨g,e,w,hg',hw⟩ := represented_normalized_factor hg he hs
  have hn : raw a b=δ*((unitWord e:Oˣ)*(w^5:O)) := by
    simpa only [raw,δ,t,unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,coe_explicitUnit] using hg'.trans (congrArg ((2-t)*·) hw)
  obtain ⟨f,z,hz⟩ := scaled_twist hn
  have hd := forced_sum hg he hs hodd hz
  have h101 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 101).mpr ((by decide : (101:ℤ) ∣ 27371).trans hd)
  have hb : (b:F) = -a := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h101)
  have ha : (a:F) ≠ 0 := by
    intro h0
    exact nonzero_residues (SeventeenFactorDescent.coprime_inputs hg he) (by rw [hb,h0,neg_zero]) h0
  have h0 : e=0 := by
    apply independent_at_one
    refine ⟨((a:F)^2)⁻¹,fun j => ⟨reduce101 j w,?_⟩⟩
    have h := congrArg (specialize (trace j) (trace_roots j)) (hg'.trans (congrArg ((2-t)*·) hw))
    simp only [map_add,map_pow,map_intCast,map_mul,map_sub,map_ofNat,specialize_trace,specialized_word,
      hb] at h
    have hδ : (2:F)-trace j ≠ 0 := (show ∀ j, (2:F)-trace j ≠ 0 by decide) j
    have hh : (a:F)^2=(∏ i, circular (trace j) i ^ (e i).val)*(reduce101 j w)^5 := by
      apply mul_left_cancel₀ hδ
      change _ = _ * (_ * (specialize (trace j) (trace_roots j) w)^5)
      linear_combination h
    rw [mul_assoc,← hh]
    simp [quad,ha]
  refine ⟨hd,w,?_⟩
  subst e
  simpa [hw] using hg'

open SeventeenOddFrobenius

private theorem local_base {q : ℕ} [Fact (Nat.Prime q)] (h17 : (17:ZMod q) ≠ 0)
    {a b v : ℤ} (hab : IsCoprime a b) (hs : (q:ℤ) ∣ a+b)
    (hv : SeventeenFactorDescent.cofactor (a^2+b^2) (a*b)=17*v^5) :
    (a:ZMod q) ≠ 0 ∧ (a:ZMod q)^16=(v:ZMod q)^5 := by
  have hsum := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hs
  have hb : (b:ZMod q) = -a := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum)
  refine ⟨fun h => nonzero_residues hab (by rw [hb,h,neg_zero]) h,?_⟩
  apply mul_left_cancel₀ h17
  unfold SeventeenFactorDescent.cofactor at hv
  have h := congrArg (fun n : ℤ => (n:ZMod q)) hv
  push_cast at h
  rw [hb] at h
  linear_combination h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem candidates :
    (∀ a : F, a ≠ 0 → (a^16)^21=a^16 → freyTrace 101 a = 9 ∨ freyTrace 101 a = -9) ∧
    (∀ a : G, a ≠ 0 → (a^16)^55=a^16 → freyTrace 271 a = 1 ∨ freyTrace 271 a = -1) := by
  constructor <;> decide +kernel

/-- Of the three global choices in Jaswal A.9, the only possible one is
D=4. Both Frobenius trace congruences then have a fixed sign. -/
theorem only_four {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b)
    {d : ℕ} (hd : d ∈ ([4,16,64] : List ℕ))
    (h101 : freyTrace 101 a % 17 = pointTrace 101 d % 17)
    (h271 : freyTrace 271 a % 17 = pointTrace 271 d % 17) :
    d=4 ∧ freyTrace 101 a=9 ∧ freyTrace 271 a= -1 := by
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 271) := ⟨by norm_num⟩
  obtain ⟨u,v,_,hv,_,_⟩ := integer_descent hg he hs
  have haux := (untwisted hg he hs hodd).1
  have hcop := SeventeenFactorDescent.coprime_inputs hg he
  obtain ⟨hn1,h1⟩ := local_base (q := 101) (by decide) hcop ((by decide : (101:ℤ) ∣ 27371).trans haux) hv
  obtain ⟨hn2,h2⟩ := local_base (q := 271) (by decide) hcop ((by decide : (271:ℤ) ∣ 27371).trans haux) hv
  have t1 := candidates.1 a hn1 (by rw [h1]; exact (show ∀ z : F, (z^5)^21=z^5 by decide +kernel) v)
  have t2 := candidates.2 a hn2 (by rw [h2]; exact (show ∀ z : G, (z^5)^55=z^5 by decide +kernel) v)
  have ref : ([4,16,64] : List ℕ).map (fun n => (n,pointTrace 101 n,pointTrace 271 n)) =
      [(4,9,-1),(16,-11,29),(64,-31,-41)] := by decide +kernel
  have hh := List.mem_map_of_mem (f := fun n => (n,pointTrace 101 n,pointTrace 271 n)) hd
  rw [ref] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with h | h | h <;> rcases t1 with h1 | h1 <;> rcases t2 with h2 | h2 <;> omega

/-- Every nonzero ramified odd-base solution gives a point with rational
ordinate on one fixed genus-two curve over the real conductor-17 field. -/
theorem ramified_curve_point {a b c : ℤ} (hn : a*b*c ≠ 0)
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^17+b^17=c^5)
    (hs : (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    ∃ x : K, (2-realTrace)*(16*17^4*(elevenOrdinate a b : K))^2 =
      (2-realTrace)*x^5-2^8*17^8*(2+realTrace) := by
  obtain ⟨u,v,hu,_,hc,_⟩ := integer_descent hg he hs
  obtain ⟨_,w,hw⟩ := untwisted hg he hs hodd
  have hu0 : u ≠ 0 := by rintro rfl; simp [hc] at hn
  have hs0 : (a:K)+b ≠ 0 := by
    have h : a+b ≠ 0 := hu ▸ mul_ne_zero (by decide) (pow_ne_zero 5 hu0)
    exact_mod_cast h
  have hpow : (a:K)+b=17^4*(u:K)^5 := by exact_mod_cast hu
  have hw' := congrArg (algebraMap O K) hw
  simp only [map_add,map_pow,map_intCast,map_mul,map_sub,map_ofNat] at hw'
  change (a:K)^2+(b:K)^2+realTrace*(a*b)=(2-realTrace)*(w:K)^5 at hw'
  refine ⟨4*(w:K)/(u:K)^2,?_⟩
  have hcst : (u:K)^10=((a:K)+b)^2/17^8 := by rw [hpow]; ring
  simp only [elevenOrdinate,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_intCast,
    div_pow,← pow_mul,show 2*5=10 by decide,hcst]
  field_simp [hs0]
  linear_combination 1024*hw'

end Proofs.Beal.SeventeenRamifiedSieve
