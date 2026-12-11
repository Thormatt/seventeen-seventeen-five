module

public import Proofs.Beal.SeventeenKummerNormSwap
public import Proofs.Beal.SeventeenReducedCharacter
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Function norm witnesses after splitting the constants of the reduced divisor -/

@[expose] public section
namespace Proofs.Beal.SeventeenSplitFunctionNorm

open Polynomial SeventeenKummerNormSwap
noncomputable section
variable {K : Type*} [Field K]

abbrev line (a : K) : RatFunc K := RatFunc.X - RatFunc.C a
abbrev radicand (d : K) : RatFunc K := RatFunc.X ^ 2 - RatFunc.C d
abbrev HasNorm (d : K) (f : RatFunc K) := ∃ v : Quintic (radicand d), Algebra.norm (RatFunc K) v = f

private theorem clear_fifth (p q : K[X]) (hq : q ≠ 0) (z : RatFunc K)
    (eq : z ^ 5 = algebraMap _ (RatFunc K) p / algebraMap _ (RatFunc K) q) :
    z.num ^ 5 * q = p * z.denom ^ 5 := by
  apply RatFunc.algebraMap_injective K
  simp only [map_mul, map_pow]
  nth_rw 1 [← z.num_div_denom] at eq
  rw [div_pow, div_eq_div_iff (pow_ne_zero 5 (RatFunc.algebraMap_ne_zero z.denom_ne_zero))
    (RatFunc.algebraMap_ne_zero hq)] at eq
  exact eq

private theorem irreducible_poly (p : K[X]) (hp : p ≠ 0) (hdeg : ¬ 5 ∣ p.natDegree) :
    Irreducible (X ^ 5 - C (algebraMap _ (RatFunc K) p)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro z eq
  have prod := clear_fifth p 1 one_ne_zero z (by simpa using eq)
  rw [mul_one] at prod
  have deg := congrArg natDegree prod
  rw [natDegree_mul hp (pow_ne_zero 5 z.denom_ne_zero), natDegree_pow, natDegree_pow] at deg
  omega

theorem radicand_irreducible (d : K) : Irreducible (X ^ 5 - C (radicand d)) := by
  have H := irreducible_poly (X ^ 2 - C d) (X_pow_sub_C_ne_zero (by decide) d)
    (by rw [natDegree_X_pow_sub_C]; decide)
  simpa only [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using H

private theorem line_irreducible (a : K) : Irreducible (X ^ 5 - C (line a)) := by
  have H := irreducible_poly (X - C a) (X_sub_C_ne_zero a) (by rw [natDegree_X_sub_C]; decide)
  simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using H

private theorem line_ne_zero (a : K) : line a ≠ 0 := by
  simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    using RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)

private theorem mult_pow (p : K[X]) (hp : p ≠ 0) (a : K) (n : ℕ) :
    rootMultiplicity a (p ^ n) = n * rootMultiplicity a p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih, Nat.succ_mul]

/-- The simple zero of the numerator certifies irreducibility even though both
numerator and denominator have degree one. -/
theorem ratio_irreducible (a b : K) (ab : a ≠ b) :
    Irreducible (X ^ 5 - C (line a / line b)) := by
  classical
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro z eq
  have nz : z ≠ 0 := by
    rintro rfl
    exact div_ne_zero (line_ne_zero a) (line_ne_zero b) (by simpa using eq.symm)
  have prod := clear_fifth (X - C a) (X - C b) (X_sub_C_ne_zero b) z
    (by simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using eq)
  have ord := congrArg (rootMultiplicity a) prod
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 (RatFunc.num_ne_zero nz)) (X_sub_C_ne_zero b)),
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) (pow_ne_zero 5 z.denom_ne_zero)),
    mult_pow _ (RatFunc.num_ne_zero nz), mult_pow _ z.denom_ne_zero,
    rootMultiplicity_X_sub_C_self, rootMultiplicity_X_sub_C] at ord
  simp only [ab, ite_false] at ord
  omega

section Factors
variable {F : Type*} [Field F] (r q : F) (hr : IsPrimitiveRoot r 5)
variable [Fact (Irreducible (X ^ 5 - C q))]

private def factor (s : F) : Quintic q := 1 - s • gen q
include hr in
private theorem factor_norm (s : F) : Algebra.norm F (factor q s) = 1 - s ^ 5 * q := by
  simpa only [factor, map_one, one_pow] using norm_linear q r 1 s hr

include hr in
private theorem scalar_norm (s : F) : Algebra.norm F (algebraMap F (Quintic q) s) = s ^ 5 := by
  simpa using norm_linear q r s 0 hr

include hr in
private theorem translated_norm (s : F) :
    Algebra.norm F (gen q - algebraMap F (Quintic q) s) = q - s ^ 5 := by
  have H := norm_linear q r (-s) (-1) hr
  rw [map_neg, neg_smul, one_smul] at H
  rw [show gen q - algebraMap F _ s = -algebraMap F _ s - -gen q by ring, H]
  ring

private def fieldNorm : Quintic q →*₀ F where
  __ := Algebra.norm F
  map_zero' := by
    let : Module.Finite F (Quintic q) := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C q (by decide : 5 ≠ 0))).finite
    exact Algebra.norm_zero

end Factors

/-- Two conjugate evaluation products determine both linear factors in
the reversed Kummer norm, even when neither evaluation is a fifth power. -/
private theorem ratios {a b e x y w : K}
    (hx : x^5=(a-e)*(a+e)) (hy : y^5=(b-e)*(b+e)) (hw : w^5=(a-e)*(b-e))
    (xn : x≠0) (wn : w≠0) :
    (-y/w)^5*(a-e)= -(b+e) ∧ (-w/x)^5*(a+e)= -(b-e) := by
  have nw : (a-e)*(b-e)≠0 := hw ▸ pow_ne_zero 5 wn
  have nx : (a-e)*(a+e)≠0 := hx ▸ pow_ne_zero 5 xn
  constructor
  · rw [div_pow,show (-y)^5= -(y^5) by ring,hy,hw]
    field_simp [mul_ne_zero_iff.mp nw |>.1,mul_ne_zero_iff.mp nw |>.2]
  · rw [div_pow,show (-w)^5= -(w^5) by ring,hw,hx]
    field_simp [mul_ne_zero_iff.mp nx |>.1,mul_ne_zero_iff.mp nx |>.2]

private theorem reversed_factor (Y a b e k : K) (cross : k^5*(a-e)= -(b+e)) :
    ((Y+b)-k^5*(Y-a))*(a-e)=(a+b)*(Y-e) := by
  linear_combination -(Y-a)*cross

/-- With q=(Y-a)/(Y+b), this is the equality that g=Y²-e² is the norm
of x(1-sη)(1-tη)/(1-η)² over the extension η⁵=q. -/
private theorem reversed_norm (Y a b e x s t : K)
    (base : x^5=(a-e)*(a+e)) (hs : s^5*(a-e)= -(b+e)) (ht : t^5*(a+e)= -(b-e))
    (yn : Y+b≠0) (ab : a+b≠0) :
    let q := (Y-a)/(Y+b)
    x^5*(1-s^5*q)*(1-t^5*q)/(1-q)^2=Y^2-e^2 := by
  dsimp
  have f := reversed_factor Y a b e s hs
  have g := reversed_factor Y a b (-e) t (by rw [sub_neg_eq_add]; linear_combination ht)
  simp only [sub_neg_eq_add] at g
  have den : 1-(Y-a)/(Y+b)=(a+b)/(Y+b) := by field_simp [yn]; ring
  have left (z : K) : 1-z^5*((Y-a)/(Y+b))=((Y+b)-z^5*(Y-a))/(Y+b) := by
    field_simp [yn]
  have simple (k h : K) (r : K) (id : ((Y+b)-k^5*(Y-a))*h=(a+b)*r) :
      h*(1-k^5*((Y-a)/(Y+b)))/(1-(Y-a)/(Y+b))=r := by
    rw [den,left,←mul_div_assoc,div_div_div_cancel_right₀ yn,div_eq_iff (by exact ab)]
    simpa only [mul_comm] using id
  have fs := simple s (a-e) (Y-e) f
  have ft := simple t (a+e) (Y+e) g
  have combine := congrArg₂ (·*·) fs ft
  rw [show Y^2-e^2=(Y-e)*(Y+e) by ring,←combine,base]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

private theorem mixed_forward (Y a b e x y w r : K) (hr : IsPrimitiveRoot r 5)
    (hx : x^5 = (a-e)*(a+e)) (hy : y^5 = (b-e)*(b+e)) (hw : w^5 = (a-e)*(b-e))
    (xn : x ≠ 0) (wn : w ≠ 0) (yn : Y+b ≠ 0) (ab : a+b ≠ 0)
    [Fact (Irreducible (X ^ 5 - C (Y^2-e^2)))]
    [Fact (Irreducible (X ^ 5 - C ((Y-a)/(Y+b))))] :
    ∃ k : Quintic (Y^2-e^2), Algebra.norm K k = (Y-a)*(Y-b) := by
  let q := (Y-a)/(Y+b)
  let g := Y^2-e^2
  let s := -y/w
  let t := -w/x
  let N := fieldNorm q
  let h : Quintic q := algebraMap K _ x * factor q s * factor q t / factor q 1 ^ 2
  have hn : Algebra.norm K h = g := by
    change N (algebraMap K _ x * factor q s * factor q t / factor q 1 ^ 2) = _
    rw [map_div₀, map_mul, map_mul, map_pow]
    change Algebra.norm K (algebraMap K _ x) * Algebra.norm K (factor q s) *
      Algebra.norm K (factor q t) / Algebra.norm K (factor q 1) ^ 2 = _
    rw [scalar_norm r q hr, factor_norm r q hr, factor_norm r q hr, factor_norm r q hr, one_pow, one_mul]
    obtain ⟨hs, ht⟩ := ratios hx hy hw xn wn
    exact reversed_norm Y a b e x s t hx hs ht yn ab
  obtain ⟨k, hk⟩ := norm_swap g q r hr h hn
  refine ⟨k * (gen g - algebraMap K _ y), ?_⟩
  rw [map_mul, hk, translated_norm r g hr]
  have diff : g-y^5 = (Y-b)*(Y+b) := by dsimp [g]; rw [hy]; ring
  rw [diff]
  dsimp [q]
  field_simp [yn]

private theorem single_forward (Y a e x w r : K) (hr : IsPrimitiveRoot r 5)
    (hx : x^5 = (a-e)*(a+e)) (hw : w^5 = a-e) (xn : x ≠ 0) (wn : w ≠ 0)
    [Fact (Irreducible (X ^ 5 - C (Y^2-e^2)))] [Fact (Irreducible (X ^ 5 - C (Y-a)))] :
    ∃ k : Quintic (Y^2-e^2), Algebra.norm K k = Y-a := by
  let q := Y-a
  let s := -1/w
  let t := -w/x
  have hs : s^5*(a-e) = -1 := by dsimp [s]; rw [← hw, div_pow]; field_simp
  have ht : t^5*(a+e) = -1 := by
    dsimp [t]
    rw [div_pow, show (-w)^5 = -(w^5) by ring]
    field_simp [xn]
    rw [hw, hx]
  have left : (a-e)*(1-s^5*q) = Y-e := by dsimp [q]; linear_combination -(Y-a)*hs
  have right : (a+e)*(1-t^5*q) = Y+e := by dsimp [q]; linear_combination -(Y-a)*ht
  apply norm_swap _ q r hr (algebraMap K _ x * factor q s * factor q t)
  rw [map_mul, map_mul, scalar_norm r q hr, factor_norm r q hr, factor_norm r q hr, hx]
  linear_combination (a+e)*(1-t^5*q)*left + (Y-e)*right

private theorem radicand_square (e : K) : radicand (e^2) = RatFunc.X^2 - RatFunc.C e ^ 2 := by
  unfold radicand
  rw [map_pow]

private theorem cover_fact (e : K) :
    Fact (Irreducible (X ^ 5 - C (RatFunc.X ^ 2 - RatFunc.C e ^ 2))) := by
  rw [← radicand_square]
  exact ⟨radicand_irreducible _⟩

/-- With one ordinate, its fifth-power evaluation gives a norm witness on the
actual quintic function field over the chosen constants. -/
theorem single (a e x w r : K) (hr : IsPrimitiveRoot r 5)
    (hx : x^5 = (a-e)*(a+e)) (hw : w^5 = a-e) (xn : x ≠ 0) :
    HasNorm (e^2) (line a) := by
  let f := RatFunc.C (K := K)
  have wn : w ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide)] at hw
    rw [← hw, zero_mul] at hx
    exact pow_ne_zero 5 xn hx
  let := cover_fact e
  let := Fact.mk (line_irreducible a)
  have H := single_forward RatFunc.X (f a) (f e) (f x) (f w) (f r)
    (hr.map_of_injective f.injective)
    (by simpa only [map_pow, map_mul, map_sub, map_add] using congrArg f hx)
    (by simpa only [map_pow, map_sub] using congrArg f hw)
    ((map_ne_zero_iff f f.injective).mpr xn) ((map_ne_zero_iff f f.injective).mpr wn)
  unfold HasNorm
  rw [radicand_square]
  exact H

/-- Includes opposite ordinates, repeated ordinates, and mixed pairs whose
product of evaluations is a fifth power. -/
theorem pair (a b e x y w r : K) (hr : IsPrimitiveRoot r 5)
    (hx : x^5 = (a-e)*(a+e)) (hy : y^5 = (b-e)*(b+e))
    (hw : w^5 = (a-e)*(b-e)) (xn : x ≠ 0) (yn : y ≠ 0) :
    HasNorm (e^2) (line a * line b) := by
  let f := RatFunc.C (K := K)
  let := cover_fact e
  by_cases ab : a+b = 0
  · have opp : a = -b := eq_neg_of_add_eq_zero_left ab
    subst a
    let g : RatFunc K := RatFunc.X ^ 2 - f e ^ 2
    have H : ∃ k : Quintic g, Algebra.norm (RatFunc K) k = line (-b)*line b := by
      refine ⟨gen g - algebraMap _ _ (f y), ?_⟩
      rw [translated_norm (f r) g (hr.map_of_injective f.injective)]
      change RatFunc.X ^ 2 - f e ^ 2 - f y ^ 5 = (RatFunc.X - f (-b))*(RatFunc.X - f b)
      rw [← map_pow f y, hy, map_mul, map_sub, map_add, map_neg]
      ring
    unfold HasNorm
    rw [radicand_square]
    exact H
  · have n1 := left_ne_zero_of_mul (hx ▸ pow_ne_zero 5 xn)
    have n2 := left_ne_zero_of_mul (hy ▸ pow_ne_zero 5 yn)
    have wn : w ≠ 0 := by intro hz; rw [hz, zero_pow (by decide)] at hw; exact mul_ne_zero n1 n2 hw.symm
    have line_b : line (-b) = RatFunc.X + f b := by dsimp [line, f]; rw [map_neg, sub_neg_eq_add]
    have neq : a ≠ -b := fun h => ab (by rw [h, neg_add_cancel])
    have irr := ratio_irreducible a (-b) neq
    rw [line_b] at irr
    let := Fact.mk irr
    have H := mixed_forward RatFunc.X (f a) (f b) (f e) (f x) (f y) (f w) (f r)
      (hr.map_of_injective f.injective)
      (by simpa only [map_pow, map_mul, map_sub, map_add] using congrArg f hx)
      (by simpa only [map_pow, map_mul, map_sub, map_add] using congrArg f hy)
      (by simpa only [map_pow, map_mul, map_sub] using congrArg f hw)
      ((map_ne_zero_iff f f.injective).mpr xn) ((map_ne_zero_iff f f.injective).mpr wn)
      (line_b ▸ line_ne_zero (-b)) (by rw [← map_add]; exact (map_ne_zero_iff f f.injective).mpr ab)
    unfold HasNorm
    rw [radicand_square]
    exact H

open ElevenAffineRing SeventeenCurveDescent SeventeenKummerEvaluation SeventeenReducedCharacter

/-- The ordinate polynomial of a split reduced divisor is a field norm if
its ordinary resultant is a fifth power. Multiplicities are retained. -/
theorem split_divisor (u v : K[X]) (e r : K) (hr : IsPrimitiveRoot r 5)
    (mon : u.Monic) (sp : u.Splits) (deg : u.natDegree ≤ 2) (cn : u.coeff 0 ≠ 0)
    (cv : u ∣ branchPolynomial (-(e ^ 2)) - v ^ 2) (fifth : ∃ w : K, w ^ 5 = value u v e) :
    HasNorm (e^2) (algebraMap K[X] (RatFunc K) (ordinatePoly u.roots v)) := by
  classical
  obtain ⟨w, hw⟩ := fifth
  rw [value_on_split u v mon sp] at hw
  have root_data (x : K) (hx : x ∈ u.roots) :
      x ^ 5 = (v.eval x - e)*(v.eval x + e) ∧ x ≠ 0 := by
    have root := (mem_roots mon.ne_zero).mp hx
    have ev := eval_eq_zero_of_dvd_of_eval_eq_zero cv root
    simp only [branchPolynomial, eval_sub, eval_pow, eval_X, eval_C] at ev
    constructor
    · linear_combination ev
    · rintro rfl; exact cn (by simpa only [IsRoot, coeff_zero_eq_eval_zero] using root)
  have card := u.card_roots'.trans deg
  rcases (show u.roots.card = 0 ∨ u.roots.card = 1 ∨ u.roots.card = 2 by omega) with z | o | t
  · rw [Multiset.card_eq_zero.mp z]
    exact ⟨1, by simp [ordinatePoly]⟩
  · obtain ⟨x, eq⟩ := Multiset.card_eq_one.mp o
    obtain ⟨curve,nz⟩ := root_data x (by simp [eq])
    simp only [eq, Multiset.map_singleton, Multiset.prod_singleton] at hw
    simpa [eq, ordinatePoly, line] using single (v.eval x) e x w r hr curve hw nz
  · obtain ⟨x,y,eq⟩ := Multiset.card_eq_two.mp t
    obtain ⟨cx,nx⟩ := root_data x (by simp [eq])
    obtain ⟨cy,ny⟩ := root_data y (by simp [eq])
    simp only [eq, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at hw
    simpa [eq, Multiset.insert_eq_cons, ordinatePoly, line] using pair (v.eval x) (v.eval y) e x y w r hr cx cy hw nx ny

local instance (d : K) : Module.Free K[X] (Cover d) := Module.Free.of_basis (basis d).basis
local instance (d : K) : Module.Finite K[X] (Cover d) := (basis d).finite

/-- The field norm produced above generates the relative norm of the actual
graph ideal, over constants where the reduced abscissa polynomial splits. -/
theorem split_graph_norm [CharZero K] (u v : K[X]) (e r : K) (hr : IsPrimitiveRoot r 5)
    [IsDedekindDomain (Cover (e^2))] (en : e ≠ 0)
    (mon : u.Monic) (sp : u.Splits) (deg : u.natDegree ≤ 2) (cn : u.coeff 0 ≠ 0)
    (cv : u ∣ branchPolynomial (-(e ^ 2)) - v ^ 2) (fifth : ∃ w : K, w ^ 5 = value u v e) :
    Ideal.relNorm K[X] (graph (e^2) u v) = Ideal.span {ordinatePoly u.roots v} ∧
    HasNorm (e^2) (algebraMap K[X] (RatFunc K) (ordinatePoly u.roots v)) := by
  have roots : rootPoly u.roots = u := (sp.eq_prod_roots_of_monic mon).symm
  exact ⟨by simpa only [roots] using split_norm (pow_ne_zero 2 en) u.roots v (by rw [roots]; exact cv),
    split_divisor u v e r hr mon sp deg cn cv fifth⟩

end
end Proofs.Beal.SeventeenSplitFunctionNorm
