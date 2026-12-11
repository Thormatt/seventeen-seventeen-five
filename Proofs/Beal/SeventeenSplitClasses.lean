module

public import Proofs.Beal.SeventeenReduction

/-! # Projective unit classes at the split primes 101 and 271 -/

@[expose] public section
namespace Proofs.Beal.SeventeenSplitClasses

open SeventeenUnitSieve
open scoped Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

instance prime101 : Fact (Nat.Prime 101) := ⟨by decide⟩
instance prime271 : Fact (Nat.Prime 271) := ⟨by decide⟩

abbrev G := ZMod 271
abbrev Word := Fin 7 → ZMod 5
abbrev Square := Matrix (Fin 7) (Fin 7) (ZMod 5)

def trace271 (j : Fin 8) : G := ([15,35,68,78,120,134,139,223] : List G).get j

theorem trace271_roots : ∀ j, traceRelation (trace271 j) = 0 := by decide +kernel

def quad {R : Type*} [CommRing R] (t : Fin 8 → R) (r : R) (j : Fin 8) : R :=
  r^2 + t j*r + 1

/-- A common projective scale is allowed in all eight fifth-power tests. -/
def Admissible {R : Type*} [Field R] (t : Fin 8 → R) (r : R) (e : Word) : Prop :=
  ∃ s : R, ∀ j, ∃ w : R, quad t r j = s*(∏ i, circular (t j) i ^ (e i).val)*w^5

private def decode {R : Type*} [Field R] [DecidableEq R] (z x : R) : ZMod 5 :=
  if x = 1 then 0 else if x = z then 1 else if x = z^2 then 2 else if x = z^3 then 3 else 4

private def character {R : Type*} [Field R] [DecidableEq R] (z : R) (k : ℕ) (x : R) : ZMod 5 :=
  decode z (x^k)

private theorem character_mul {R : Type*} [Field R] [DecidableEq R] (z : R) (k : ℕ)
    (hex : ∀ x : R, x ≠ 0 → z^(character z k x).val = x^k)
    (hz : ∀ i j : ZMod 5, decode z (z^i.val * z^j.val) = i+j)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    character z k (x*y) = character z k x + character z k y := by
  change decode z ((x*y)^k) = _
  rw [mul_pow, ← hex x hx, ← hex y hy, hz]

private theorem character_word {R : Type*} [Field R] (log : R → ZMod 5) (h1 : log 1 = 0)
    (hm : ∀ x y : R, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y)
    (x : Fin 7 → R) (hn : ∀ i, x i ≠ 0) (e : Word) :
    log (∏ i, x i ^ (e i).val) = ∑ i, e i * log (x i) := by
  have hp (a : R) (ha : a ≠ 0) (n : ℕ) : log (a^n) = n * log a := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hm _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ]; ring
  suffices h : ∀ s : Finset (Fin 7), log (∏ i ∈ s, x i ^ (e i).val) = ∑ i ∈ s, e i * log (x i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hm, hp _ (hn i), ZMod.natCast_zmod_val, ih]
    · exact pow_ne_zero _ (hn i)
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hn j))

private def digit (n : ℕ) (i : Fin 7) : ZMod 5 := (n / 5^i.val : ℕ)
private def pack (w : Word) : ℕ := ∑ i, (w i).val * 5^i.val

/-- Recover the exponent word from differences of local fifth-power characters. -/
private theorem recover {R : Type*} [Field R] (t : Fin 8 → R) (log : R → ZMod 5)
    (h1 : log 1 = 0) (hm : ∀ x y : R, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y)
    (h5 : ∀ x : R, x ≠ 0 → log (x^5) = 0)
    (hunit : ∀ j i, circular (t j) i ≠ 0) (hn : ∀ r j, quad t r j ≠ 0)
    (m inv : Square) (hmatrix : ∀ j i : Fin 7,
      m j i = log (circular (t j.succ) i) - log (circular (t 0) i))
    (hinv : inv * m = 1) (r : R) (code : ℕ)
    (hcode : ∀ j : Fin 7, (m *ᵥ digit code) j = log (quad t r j.succ) - log (quad t r 0))
    {e : Word} (he : Admissible t r e) : e = digit code := by
  obtain ⟨s,hs⟩ := he
  have hlog (j : Fin 8) : log (quad t r j) = log s + ∑ i, e i * log (circular (t j) i) := by
    obtain ⟨w,hw⟩ := hs j
    have nz := hn r j
    rw [hw] at nz
    have hwz := (mul_ne_zero_iff.mp nz)
    have hsz := mul_ne_zero_iff.mp hwz.1
    rw [hw, hm _ _ hwz.1 hwz.2, hm _ _ hsz.1 hsz.2, h5 w (fun h => by simp [h] at hwz),
      add_zero, character_word log h1 hm _ (hunit j)]
  have h : m *ᵥ e = m *ᵥ digit code := by
    funext j
    rw [hcode, hlog, hlog, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmatrix]
    ring
  have eq := congrArg (inv.mulVec) h
  simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using eq

private def matrix101 : Square :=
  !![2,4,0,3,3,0,3;
     3,0,1,0,3,0,0;
     4,4,0,0,3,4,3;
     3,3,1,0,4,0,3;
     3,3,4,3,4,0,4;
     0,4,2,0,0,2,0;
     0,0,1,1,4,2,1]

private def inverse101 : Square :=
  !![2,4,3,0,1,3,1;
     3,1,1,4,0,2,1;
     1,3,1,1,4,3,0;
     4,1,1,3,2,0,3;
     1,2,0,3,1,1,4;
     3,0,2,1,1,1,3;
     0,3,4,2,3,1,1]

private def codes101 : Array ℕ := #[
  0,2,18565,38589,3634,34585,72329,72932,68046,60018,29,30535,
  27996,55609,22301,21681,27823,72329,75495,27823,57420,34192,27732,27732,
  37805,36505,9530,21681,57166,72932,12874,54840,59610,61152,38589,9530,
  34692,5602,68046,16603,7794,74348,18044,8804,38575,60018,30535,8804,
  7794,61152,70091,18565,24417,32802,70435,40246,48876,16603,70435,27996,
  59610,32802,38575,11160,12874,22301,48984,61968,24417,74348,55609,5602,
  38880,75495,37647,48984,3634,34192,18597,18597,37805,34585,22815,57166,
  47212,22815,37647,34692,54840,18044,40246,29,48876,11160,38880,47212,
  57420,36505,61968,70091,19531]

private def code101 (r : F) := codes101[r.val]!
private def log101 : F → ZMod 5 := character 95 20

private theorem matrix101_spec : ∀ j i : Fin 7, matrix101 j i =
    log101 (circular (trace j.succ) i) - log101 (circular (trace 0) i) := by
  let (j i : Fin 7) : Decidable (matrix101 j i = log101 (circular (trace j.succ) i) - log101 (circular (trace 0) i)) :=
    (inferInstance : DecidableEq (ZMod 5)) _ _
  decide

private theorem recover101 (r : F) (e : Word) (h : Admissible trace r e) :
    e = digit (code101 r) := by
  apply recover trace log101 (by decide) (fun _ _ => character_mul 95 20
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    matrix101 inverse101 matrix101_spec _ r _ _ h
  · ext i j
    exact (show ∀ i j : Fin 7, (inverse101 * matrix101) i j =
      (if i = j then 1 else 0) by decide +kernel) i j
  · exact (show ∀ x : F, ∀ j : Fin 7, (matrix101 *ᵥ digit (code101 x)) j =
      log101 (quad trace x j.succ) - log101 (quad trace x 0) by decide +kernel) r

private def matrix271 : Square :=
  !![3,4,3,3,0,4,3;
     4,4,4,3,0,1,0;
     4,0,0,4,0,1,4;
     1,0,4,0,1,1,0;
     4,0,3,3,4,4,4;
     0,1,4,4,1,1,1;
     0,4,4,3,1,0,4]

private def inverse271 : Square :=
  !![2,3,0,4,1,1,1;
     3,2,1,3,4,1,0;
     1,3,4,2,3,0,1;
     1,0,3,1,1,3,2;
     1,1,3,3,2,1,4;
     3,4,1,1,0,3,1;
     0,1,2,1,3,4,3]

private def codes271 : Array ℕ := #[
  0,2,50371,28538,60417,74431,70636,38063,12755,10936,62109,27970,
  62414,5748,69277,1327,17055,17055,50152,11553,39823,46065,51215,75390,
  65044,34218,27027,64098,649,5,42268,76466,28548,25389,12755,76466,
  48859,51215,12387,71488,29617,21964,26265,15772,26601,17801,839,70875,
  20736,4584,16370,67772,69600,68179,34062,32999,69374,18548,48671,39054,
  8097,29617,70656,48411,16599,26669,24284,75561,60417,32999,3546,26265,
  16599,27027,27970,45937,64443,41418,42102,64620,43654,6545,22891,23711,
  18057,61518,59041,6545,41418,75561,77431,30060,24430,32162,9861,11493,
  20736,11493,61229,25938,38545,33492,32162,16370,59041,77519,5844,12387,
  68228,24430,34601,4209,64552,62414,65832,25389,35859,62868,66184,21964,
  54497,69374,39823,68726,56967,20832,65832,34290,48859,40639,68726,8097,
  27888,68228,50878,76418,50371,30060,69750,71488,55283,19913,46065,70257,
  28548,42291,5748,39054,19913,3200,13511,3546,47679,70656,26601,38063,
  29567,42291,49492,45937,23711,33492,75022,69750,40969,75390,43654,55963,
  40468,57989,34601,18057,69600,70875,37862,361,37862,4584,57989,75022,
  50878,28538,47698,48079,31447,55963,67772,38545,4209,64443,31447,77519,
  65044,24284,48079,22891,64552,64829,24746,42083,55594,54497,38480,39435,
  47698,42102,34218,42083,15772,66184,8452,55283,56967,69277,11553,13511,
  38480,74431,839,25938,61518,40468,9861,361,61229,68179,70636,62868,
  48411,55594,47679,8452,27888,40969,58585,70257,2341,53835,29567,34290,
  2341,10936,649,5,62109,24746,26669,64620,5844,58585,40639,3200,
  18548,1327,33273,33273,50152,48671,20832,49492,64829,64098,42268,53835,
  35859,17801,34062,39435,77431,76418,19531]

private def code271 (r : G) := codes271[r.val]!
private def log271 : G → ZMod 5 := character 244 54

private theorem matrix271_spec : ∀ j i : Fin 7, matrix271 j i =
    log271 (circular (trace271 j.succ) i) - log271 (circular (trace271 0) i) := by
  let (j i : Fin 7) : Decidable (matrix271 j i = log271 (circular (trace271 j.succ) i) - log271 (circular (trace271 0) i)) :=
    (inferInstance : DecidableEq (ZMod 5)) _ _
  decide

private theorem recover271 (r : G) (e : Word) (h : Admissible trace271 r e) :
    e = digit (code271 r) := by
  apply recover trace271 log271 (by decide) (fun _ _ => character_mul 244 54
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    matrix271 inverse271 matrix271_spec _ r _ _ h
  · ext i j
    exact (show ∀ i j : Fin 7, (inverse271 * matrix271) i j =
      (if i = j then 1 else 0) by decide +kernel) i j
  · exact (show ∀ x : G, ∀ j : Fin 7, (matrix271 *ᵥ digit (code271 x)) j =
      log271 (quad trace271 x j.succ) - log271 (quad trace271 x 0) by decide +kernel) r

private def allowed101 : List ℕ :=
  [0,2,29,3634,5602,7794,8804,9530,11160,12874,
   16603,18044,18565,18597,19531,21681,22301,22815,24417,27732,
   27823,27996,30535,32802,34192,34585,34692,36505,37647,37805,
   38575,38589,38880,40246,47212,48876,48984,54840,55609,57166,
   57420,59610,60018,61152,61968,68046,70091,70435,72329,72932,
   74348,75495]

def doubleFirst (i : Fin 7) : ZMod 5 := if i = 0 then 2 else 0

/-- The identity class occurs on the axes, and the other two surviving
classes occur at slopes 1 and −1 respectively, at both primes. -/
theorem three_classes (r : F) (s : G) (e : Word) (hr : Admissible trace r e)
    (hs : Admissible trace271 s e) :
    (e = 0 ∧ r = 0 ∧ s = 0) ∨ (e = doubleFirst ∧ r = 1 ∧ s = 1) ∨
      (e = fun _ => 1) ∧ r = -1 ∧ s = -1 := by
  have h101 := recover101 r e hr
  have h271 := recover271 s e hs
  have eq : code101 r = code271 s := by
    have h := congrArg pack (h101.symm.trans h271)
    rw [(show ∀ x : F, pack (digit (code101 x)) = code101 x by decide +kernel) r,
      (show ∀ x : G, pack (digit (code271 x)) = code271 x by decide +kernel) s] at h
    exact h
  have mem := (show ∀ x : F, code101 x ∈ allowed101 by decide +kernel) r
  rw [eq] at mem
  rcases (show ∀ x : G, code271 x ∈ allowed101 → x=0 ∨ x=1 ∨ x= -1 by decide +kernel) s mem with h | h | h
  · subst s
    have z := (show ∀ x : F, code101 x = code271 0 → x=0 by decide +kernel) r eq
    exact Or.inl ⟨h271.trans (by funext i; exact (show ∀ i : Fin 7, digit (code271 0) i = 0 by decide) i),z,rfl⟩
  · subst s
    have z := (show ∀ x : F, code101 x = code271 1 → x=1 by decide +kernel) r eq
    exact Or.inr (.inl ⟨h271.trans (by funext i; exact (show ∀ i, digit (code271 1) i = doubleFirst i by decide) i),z,rfl⟩)
  · subst s
    have z := (show ∀ x : F, code101 x = code271 (-1) → x= -1 by decide +kernel) r eq
    exact Or.inr (.inr ⟨h271.trans (by funext i; exact (show ∀ i : Fin 7, digit (code271 (-1)) i = 1 by decide) i),z,rfl⟩)

theorem independent_at_one (e : Word) (h : Admissible trace 0 e) : e = 0 := by
  apply (recover101 0 e h).trans
  funext i
  exact (show ∀ i : Fin 7, digit (code101 0) i = 0 by decide) i

open NumberField SeventeenTraceField SeventeenReduction

theorem integral_admissible {R : Type*} [Field R] (t : Fin 8 → R)
    (ht : ∀ j, traceRelation (t j) = 0) {a b : ℤ} (hab : IsCoprime a b)
    (e : Word) (w : 𝓞 K) (hw : (a : 𝓞 K)^2+(b : 𝓞 K)^2+integralTrace*(a*b) =
      (∏ i, circular integralTrace i ^ (e i).val)*w^5) :
    Admissible t ((a : R)/b) e := by
  let f (j) := specialize (t j) (ht j)
  have eq (j) : (a : R)^2+(b : R)^2+t j*(a*b) = (∏ i, circular (t j) i ^ (e i).val)*(f j w)^5 := by
    have hh := congrArg (f j) hw
    have htrace : f j integralTrace = t j := specialize_trace _ _
    have hc (i : Fin 7) : f j (circular integralTrace i) = circular (t j) i :=
      (map_circular (f j).toRingHom integralTrace i).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,htrace])
    simpa only [map_add, map_mul, map_pow, map_intCast, htrace, map_prod, hc] using hh
  by_cases hb : (b : R) = 0
  · have ha : (a : R) ≠ 0 := by
      intro h
      obtain ⟨u,v,hv⟩ := hab.map (Int.castRingHom R)
      change u*(a : R)+v*(b : R)=1 at hv
      simp [h,hb] at hv
    refine ⟨((a : R)^2)⁻¹, fun j => ⟨f j w,?_⟩⟩
    rw [mul_assoc, ← eq]
    simp [quad, hb, ha]
  · refine ⟨((b : R)^2)⁻¹, fun j => ⟨f j w,?_⟩⟩
    rw [mul_assoc, ← eq]
    unfold quad
    field_simp
    ring

/-- Necessary alternatives for the integer bases and the integral unit word.
A zero slope includes the point at infinity, by the field convention a/0=0. -/
theorem integer_word_classes {a b : ℤ} (hab : IsCoprime a b) (e : Word) (w : 𝓞 K)
    (hw : (a : 𝓞 K)^2 + (b : 𝓞 K)^2 + integralTrace*(a*b) =
      (∏ i, circular integralTrace i ^ (e i).val)*w^5) :
    (e = 0 ∧ (27371 : ℤ) ∣ a*b) ∨ (e = doubleFirst ∧ (27371 : ℤ) ∣ a-b) ∨
      (e = fun _ => 1) ∧ (27371 : ℤ) ∣ a+b := by
  have h := three_classes ((a:F)/b) ((a:G)/b) e
    (integral_admissible trace trace_roots hab e w hw)
    (integral_admissible trace271 trace271_roots hab e w hw)
  have pair {n : ℤ} (h1 : (n : F) = 0) (h2 : (n : G) = 0) : (27371 : ℤ) ∣ n :=
    (show IsCoprime (101 : ℤ) 271 by decide).mul_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 101).mp h1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 271).mp h2)
  have same {R : Type} [Field R] {x y : R} (h : x/y=1) : x-y=0 := by
    have hy : y ≠ 0 := by rintro rfl; simp at h
    simpa using sub_eq_zero.mpr ((div_eq_iff hy).mp h)
  have opp {R : Type} [Field R] {x y : R} (h : x/y= -1) : x+y=0 := by
    have hy : y ≠ 0 := by rintro rfl; simp at h
    exact eq_neg_iff_add_eq_zero.mp (by simpa using (div_eq_iff hy).mp h)
  rcases h with ⟨he,h1,h2⟩ | ⟨he,h1,h2⟩ | ⟨he,h1,h2⟩
  · exact Or.inl ⟨he, pair (by simpa using mul_eq_zero.mpr (div_eq_zero_iff.mp h1))
      (by simpa using mul_eq_zero.mpr (div_eq_zero_iff.mp h2))⟩
  · exact Or.inr (.inl ⟨he,pair (by simpa using same h1) (by simpa using same h2)⟩)
  · exact Or.inr (.inr ⟨he,pair (by simpa using opp h1) (by simpa using opp h2)⟩)

end Proofs.Beal.SeventeenSplitClasses
