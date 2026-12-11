module

public import Proofs.Beal.SeventeenOddTangent
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # The surviving residue disks at five for the exponent-17 equation

A single integral linear functional detects the obstruction modulo 25.
It is evaluated in the power basis of the real cyclotomic integer ring. -/

@[expose] public section
namespace Proofs.Beal.SeventeenFiveDisks

open NumberField SeventeenTraceField SeventeenReduction SeventeenUnitSieve

private abbrev O := 𝓞 K
private noncomputable abbrev t : O := integralTrace
private noncomputable abbrev d : O := 2-t
private noncomputable abbrev t₅ : O := t^5-5*t^3+5*t

private theorem root_five : traceRelation t₅ = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change traceRelation ((zeta+zeta⁻¹)^5-5*(zeta+zeta⁻¹)^3+5*(zeta+zeta⁻¹))=0
  have hz := primitive.ne_zero (by decide)
  have h : (zeta+zeta⁻¹)^5-5*(zeta+zeta⁻¹)^3+5*(zeta+zeta⁻¹) =
      zeta^5+(zeta^5)⁻¹ := by field_simp; ring
  rw [h]
  exact root_relation (primitive.pow_of_coprime 5 (by decide))

private noncomputable abbrev σ : O →ₐ[ℤ] O := specialize t₅ root_five
private abbrev R (n : ℕ) := O ⧸ Ideal.span ({(n:O)} : Set O)
private noncomputable abbrev red (n : ℕ) : O →+* R n := Ideal.Quotient.mk _
private theorem char_zero (n : ℕ) : (n:R n)=0 := by
  simpa only [map_natCast] using Ideal.Quotient.mk_singleton_self (n:O)

/-- The two maps agree modulo five on the generator, hence on all integers of k. -/
private theorem frobenius_mod_five (w : O) : (5:O) ∣ σ w-w^5 := by
  let r := red 5
  have h5 : (5:R 5)=0 := char_zero 5
  let f : O →+* R 5 := {
    toFun x := (r x)^5
    map_zero' := by simp
    map_one' := by simp
    map_mul' x y := by simp [mul_pow]
    map_add' x y := by
      rw [map_add]
      linear_combination ((r x)^4*r y + 2*(r x)^3*(r y)^2 +
        2*(r x)^2*(r y)^3 + r x*(r y)^4)*h5 }
  have agree : (r.comp σ.toRingHom).toIntAlgHom = f.toIntAlgHom := by
    apply traceBasis.algHom_ext
    rw [traceBasis_gen]
    change r (σ t)=(r t)^5
    rw [specialize_trace]
    simp only [t₅,map_add,map_sub,map_pow,map_mul,show r 5 = 0 from
      (map_ofNat r 5).trans h5,zero_mul,sub_zero,add_zero]
  apply (Ideal.Quotient.eq_zero_iff_dvd (5:O) _).mp
  change r (σ w-w^5)=0
  rw [map_sub,map_pow,sub_eq_zero]
  exact DFunLike.congr_fun agree w

private theorem fifth_lift {x y : O} (h : (5:O) ∣ x-y) :
    red 25 (x^5) = red 25 (y^5) := by
  obtain ⟨r,hr⟩ := h
  have hx : x=y+5*r := by linear_combination hr
  have dz : (25:O) ∣ x^5-y^5 := by
    refine ⟨r*y^4+10*r^2*y^3+50*r^3*y^2+125*r^4*y+125*r^5, ?_⟩
    rw [hx]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dz

private theorem fifth_compatibility (w : O) :
    red 25 (σ (w^5)) = red 25 ((w^5)^5) := by
  rw [map_pow]
  exact fifth_lift (frobenius_mod_five w)

private def weight (i : ℕ) : ℤ := if i=4 then 1 else if i=5 then 10 else if i=7 then -10 else 0
private noncomputable def coeff : O →ₗ[ℤ] ℤ :=
  traceBasis.basis.constr ℤ (fun i => weight i.val)

private theorem coeff_pow (i : ℕ) (hi : i<8) : coeff (t^i) = weight i := by
  have hd : traceBasis.dim=8 := by rw [← traceBasis.finrank,RingOfIntegers.rank,degree_real]
  let j : Fin traceBasis.dim := ⟨i,hd ▸ hi⟩
  have h : traceBasis.basis j=t^i := by rw [traceBasis.basis_eq_pow,traceBasis_gen]
  rw [← h]
  exact Module.Basis.constr_basis _ _ _ _

private theorem read_congr {x y : O} (h : red 25 x=red 25 y) :
    (coeff x : ZMod 25) = (coeff y : ZMod 25) := by
  have hd := (Ideal.Quotient.eq_zero_iff_dvd (25:O) (x-y)).mp (by
    change red 25 (x-y)=0
    rw [map_sub,h,sub_self])
  obtain ⟨r,hr⟩ := hd
  have hm : x-y=(25:ℤ) • r := by simpa only [zsmul_eq_mul,Int.cast_ofNat] using hr
  have hz := congrArg coeff hm
  simp only [map_sub,map_smul,smul_eq_mul] at hz
  exact sub_eq_zero.mp (by simpa [show (25:ZMod 25)=0 by decide] using congrArg (fun n : ℤ => (n:ZMod 25)) hz)

private theorem coeff_scalar (n : ℤ) (x : O) : coeff ((n:O)*x)=n*coeff x := by
  simpa only [zsmul_eq_mul,Int.cast_id] using coeff.map_smul n x

private theorem coeff_values :
    coeff (d^5)=0 ∧ coeff (σ d)= -10 ∧ coeff (d^5*σ d)=8575 := by
  have hs : σ d=2-t₅ := by simp only [d,map_sub,map_ofNat,specialize_trace,t]
  have ht := trace_is_root
  change traceRelation t=0 at ht
  unfold traceRelation at ht
  have h₁ : d^5 = (-1:ℤ) • t^5+(10:ℤ) • t^4+(-40:ℤ) • t^3+
      (80:ℤ) • t^2+(-80:ℤ) • t^1+(32:ℤ) • t^0 := by simp [d,zsmul_eq_mul]; ring
  have h₂ : σ d = (-1:ℤ) • t^5+(5:ℤ) • t^3+(-5:ℤ) • t^1+(2:ℤ) • t^0 := by
    rw [hs]; simp [t₅,zsmul_eq_mul]; ring
  have h₃ : d^5*σ d = (-154:ℤ) • t^7+(175:ℤ) • t^6+(789:ℤ) • t^5+
      (-855:ℤ) • t^4+(-956:ℤ) • t^3+(1045:ℤ) • t^2+(-97:ℤ) • t^1+(11:ℤ) • t^0 := by
    rw [hs]; dsimp only [t₅,d]
    simp only [zsmul_eq_mul,Int.cast_ofNat,Int.cast_neg]
    linear_combination (t^2-11*t+53)*ht
  rw [h₃,h₁,h₂]
  simp only [map_add,map_zsmul]
  have hzero : coeff 1=0 := by simpa [weight] using coeff_pow 0 (by decide)
  have hone : coeff t=0 := by simpa [weight] using coeff_pow 1 (by decide)
  norm_num [hzero,hone,
    coeff_pow _ (by decide : 2<8),coeff_pow _ (by decide : 3<8),
    coeff_pow _ (by decide : 4<8),coeff_pow _ (by decide : 5<8),
    coeff_pow _ (by decide : 6<8),coeff_pow _ (by decide : 7<8),weight]

private theorem integer_five (x : ℤ) (h : (5:ZMod 25)*(x:ZMod 25)=0) : (5:ℤ) ∣ x := by
  have hd : (25:ℤ) ∣ 5*x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp (by simpa using h)
  exact (mul_dvd_mul_iff_left (by decide : (5:ℤ)≠0)).mp hd

private theorem linear_fifth {q k : ℤ} {w : O}
    (hw : w^5 = 25*(k:O)+(q:O)*d) : (5:ℤ) ∣ q := by
  have h25 : (25:R 25)=0 := char_zero 25
  have eqn : red 25 ((q:O)*σ d)=red 25 (((q^5:ℤ):O)*d^5) := by
    calc
      _ = red 25 (σ (w^5)) := by
        rw [hw]; simp only [map_mul,map_add,map_intCast,map_ofNat,h25,zero_mul,zero_add]
      _ = red 25 ((w^5)^5) := fifth_compatibility w
      _ = _ := by rw [hw]; simp only [map_pow,map_mul,map_add,map_ofNat,h25,zero_mul,
          zero_add,map_intCast,Int.cast_pow,mul_pow]
  have h := read_congr eqn
  rw [coeff_scalar,coeff_scalar,coeff_values.2.1,coeff_values.1,mul_zero] at h
  apply integer_five q
  apply (show ∀ x : ZMod 25, x*(-10)=0 → 5*x=0 by decide +kernel) (q:ZMod 25)
  simpa using h

private theorem twisted_fifth {c v u : ℤ} {w : O}
    (hw : d*w^5=(c:O)*((v:O)-5*(u:O)*d)) : (5:ℤ) ∣ c*v := by
  have near : (5:O) ∣ (c:O)*((v:O)-5*(u:O)*d)-((c*v:ℤ):O) := by
    refine ⟨-(c:O)*u*d,?_⟩; push_cast; ring
  have eqn : red 25 (((c*v:ℤ):O)*d^5 - ((5*c*u:ℤ):O)*(d^5*σ d)) =
      red 25 ((((c*v)^5:ℤ):O)*σ d) := by
    calc
      _ = red 25 (d^5*σ (d*w^5)) := by rw [hw]; simp only [map_sub,map_mul,map_intCast,
          map_ofNat,map_pow,Int.cast_mul,Int.cast_ofNat]; ring
      _ = red 25 (σ d)*red 25 ((d*w^5)^5) := by
        rw [map_mul σ d (w^5),map_mul (red 25),map_mul (red 25),fifth_compatibility]
        simp only [map_pow,map_mul]; ring
      _ = _ := by rw [hw,fifth_lift near]; simp only [map_pow,map_mul,map_intCast,Int.cast_pow]; ring
  have h := read_congr eqn
  rw [map_sub,coeff_scalar,coeff_scalar,coeff_scalar,coeff_values.1,coeff_values.2.2,
    coeff_values.2.1,mul_zero,zero_sub] at h
  have hz : -((5:ZMod 25)*c*u*8575) = (((c*v:ℤ):ZMod 25)^5)*(-10) := by simpa using h
  have van : ((5:ZMod 25)*c*u*8575)=0 := by
    rw [show (5:ZMod 25)*c*u*8575=(5*8575)*(c*u) by ring,
      show (5:ZMod 25)*8575=0 by decide,zero_mul]
  rw [van,neg_zero] at hz
  apply integer_five (c*v)
  exact (show ∀ x : ZMod 25, 0=x^5*(-10) → 5*x=0 by decide +kernel) _ hz

private theorem sum_prime_to_five {a b : ℤ} (hab : IsCoprime a b)
    (hm : (5:ℤ) ∣ a*b) : ¬ (5:ℤ) ∣ a+b := by
  intro hs
  have hp : Prime (5:ℤ) := by norm_num
  rcases hp.dvd_mul.mp hm with ha | hb
  · exact hp.not_isUnit (hab.isUnit_of_dvd' ha (by simpa using dvd_sub hs ha))
  · exact hp.not_isUnit (hab.isUnit_of_dvd' (by simpa using dvd_sub hs hb) hb)

/-- For primitive solutions of the original equation, the base product
is even exactly when it is divisible by five. -/
theorem even_iff_five {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) : (2:ℤ) ∣ a*b ↔ (5:ℤ) ∣ a*b := by
  constructor
  · intro h2
    by_contra h5
    have h17 : ¬ (17:ℤ) ∣ a+b := fun hs => SeventeenRamifiedLocal.ramified_odd hg he hs h2
    obtain ⟨_,w,hw⟩ := SeventeenEvenDescent.even_descent hg he h17 h2
    obtain ⟨k,hk⟩ := SeventeenRamifiedLocal.five_dvd_sum hg he h5
    have hs : (a:O)+b=5*(k:O) := by exact_mod_cast hk
    have eqn : w^5 = 25*((k^2:ℤ):O)+((-(a*b):ℤ):O)*d := by
      push_cast
      dsimp only [d,t]
      linear_combination -hw + ((a:O)+b+5*k)*hs
    exact h5 (by simpa using linear_fifth eqn)
  · intro h5
    by_contra h2
    have hs := sum_prime_to_five (SeventeenFactorDescent.coprime_inputs hg he) h5
    have hp : Prime (5:ℤ) := by norm_num
    obtain ⟨u,hu⟩ := h5
    have hu' : (a:O)*b=5*(u:O) := by exact_mod_cast hu
    by_cases h17 : (17:ℤ) ∣ a+b
    · obtain ⟨_,w,hw⟩ := SeventeenRamifiedSieve.untwisted hg he h17 h2
      have eqn : d*w^5=(1:ℤ)*((((a+b)^2:ℤ):O)-5*(u:O)*d) := by
        push_cast; dsimp only [d,t]; linear_combination -hw - (2-integralTrace)*hu'
      have h := twisted_fifth (c:=1) eqn
      exact hs (hp.dvd_of_dvd_pow (by simpa using h : (5:ℤ) ∣ (a+b)^2))
    · obtain ⟨w,hw⟩ := SeventeenOddTangent.numerator hg he h17 h2
      have eqn : d*w^5=((17^2:ℤ):O)*((((a+b)^2:ℤ):O)-5*(u:O)*d) := by
        push_cast; dsimp only [d,t]; linear_combination hw - 17^2*(2-integralTrace)*hu'
      have h := twisted_fifth (c:=17^2) eqn
      exact hs (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left (by decide)))

/-- The local disk depths follow from the integer factorizations. -/
theorem disk_divisibility {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) :
    ((2:ℤ) ∣ a*b → (25:ℤ) ∣ a*b ∧ ¬ (5:ℤ) ∣ a+b) ∧
    (¬ (2:ℤ) ∣ a*b → ¬ (5:ℤ) ∣ a*b ∧ (3125:ℤ) ∣ a+b) := by
  have hab := SeventeenFactorDescent.coprime_inputs hg he
  have h17prime : Prime (17:ℤ) := by norm_num
  have h5prime : Prime (5:ℤ) := by norm_num
  constructor
  · intro h2
    have h5 := (even_iff_five hg he).mp h2
    have h17 : ¬ (17:ℤ) ∣ a+b := fun h => SeventeenRamifiedLocal.ramified_odd hg he h h2
    exact ⟨twentyfive_dvd_product (p:=17) (by decide) (by decide) (by decide) hab
      (h17prime.coprime_iff_not_dvd.mpr h17).symm he h5,sum_prime_to_five hab h5⟩
  · intro h2
    have h5 := mt (even_iff_five hg he).mpr h2
    refine ⟨h5,?_⟩
    have hs := SeventeenRamifiedLocal.five_dvd_sum hg he h5
    by_cases h17 : (17:ℤ) ∣ a+b
    · obtain ⟨u,_,hu,_,_,_⟩ := SeventeenRamifiedDescent.integer_descent hg he h17
      rw [hu] at hs ⊢
      have hd := h5prime.dvd_of_dvd_pow ((h5prime.dvd_mul.mp hs).resolve_left (by decide))
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 5) _
    · obtain ⟨u,_,hu,_,_,_⟩ := SeventeenOddDescent.odd_sum_fifth hg he h17 h2
      rw [hu] at hs ⊢
      exact pow_dvd_pow_of_dvd (h5prime.dvd_of_dvd_pow hs) 5

private theorem delta_unit : IsUnit (red 25 d) := by
  let v := t^7+3*t^6-t^5-8*t^4-t^3+8*t^2+6*t+8
  have h : d*v=17 := by
    have ht := trace_is_root
    change traceRelation t=0 at ht
    unfold traceRelation at ht
    dsimp only [d,v]
    linear_combination -ht
  refine isUnit_iff_exists_inv.mpr ⟨3*red 25 v,?_⟩
  have h17 := congrArg (red 25) h
  simp only [map_mul,map_ofNat] at h17
  have h25 : (25:R 25)=0 := char_zero 25
  linear_combination 3*h17+2*h25

private theorem scalar_congr {a b : ℤ} (h : red 25 (a:O)=red 25 (b:O)) :
    (a:ZMod 25)=(b:ZMod 25) := by
  have he : red 25 ((a:O)*t^4)=red 25 ((b:O)*t^4) := by rw [map_mul,map_mul,h]
  have hh := read_congr he
  have h4 := coeff_pow 4 (by decide)
  rw [coeff_scalar,coeff_scalar,h4,show weight 4=1 by decide,mul_one,mul_one] at hh
  exact hh

private theorem conjugate_congr {x y : O} (h : red 25 x=red 25 y) :
    red 25 (σ x)=red 25 (σ y) := by
  have hd := (Ideal.Quotient.eq_zero_iff_dvd (25:O) (x-y)).mp (by
    change red 25 (x-y)=0
    rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  rw [←map_sub,←map_sub]
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  simpa only [Nat.cast_ofNat,map_ofNat] using map_dvd σ hd

private theorem rational_fifth {n : ℤ} {w : O} (h : red 25 (w^5)=red 25 (n:O)) :
    (n:ZMod 25)^5=n := by
  have hs := conjugate_congr h
  rw [map_intCast] at hs
  have eqn : red 25 ((n^5:ℤ):O)=red 25 (n:O) := calc
    _ = red 25 ((w^5)^5) := by rw [Int.cast_pow,map_pow,map_pow (red 25) (w^5),h]
    _ = _ := (fifth_compatibility w).symm.trans hs
  simpa only [Int.cast_pow] using scalar_congr eqn

private theorem odd_fourth {a b g : ℤ} {w : O}
    (hs : (25:ℤ) ∣ a+b) (h5 : ¬ (5:ℤ) ∣ g*a)
    (hw : d*w^5=(g:O)^2*((a:O)^2+(b:O)^2+t*(a*b))) :
    ((g*a:ℤ):ZMod 25)^4=1 := by
  obtain ⟨s,hs⟩ := hs
  have hh : (a:R 25)+b=25*(s:R 25) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] using congrArg (fun x : ℤ => (x:R 25)) hs
  rw [show (25:R 25)=0 from char_zero 25,zero_mul] at hh
  have hb : (b:R 25)= -a := eq_neg_of_add_eq_zero_right hh
  have hd : red 25 (w^5)=red 25 ((((g*a)^2:ℤ):O)) := by
    apply delta_unit.mul_left_cancel
    rw [←map_mul,hw]
    simp only [map_pow,map_add,map_mul,map_intCast,Int.cast_mul,Int.cast_pow,hb,d,map_sub,map_ofNat]
    ring
  have hf := rational_fifth hd
  rw [Int.cast_pow] at hf
  have hnon : (5:ZMod 25)*((g*a:ℤ):ZMod 25)≠0 := mt (integer_five _) h5
  exact (show ∀ x : ZMod 25, 5*x≠0 → (x^2)^5=x^2 → x^4=1 by decide +kernel) _ hnon hf

/-- The two integer residues modulo 25 lie on one of the two axes in the
even case, and on the antidiagonal in the odd case. The multiplier in the
fourth-power test distinguishes the two odd branches. -/
theorem residue_pairs {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) :
    (if (2:ℤ) ∣ a*b then
      (((a:ZMod 25)=0 ∨ (b:ZMod 25)=0) ∧ ((a:ZMod 25)+b)^4=1)
    else
      (a:ZMod 25)+b=0 ∧
       ((if (17:ℤ) ∣ a+b then (a:ZMod 25) else 17*a)^4=1)) := by
  have hab := SeventeenFactorDescent.coprime_inputs hg he
  have hp : Prime (5:ℤ) := by norm_num
  have h17prime : Prime (17:ℤ) := by norm_num
  by_cases h2 : (2:ℤ) ∣ a*b
  · simp only [ite_true,h2]
    obtain ⟨h25,hs⟩ := (disk_divisibility hg he).1 h2
    have hn : (5:ZMod 25)*((a:ZMod 25)+b)≠0 := by simpa using mt (integer_five _) hs
    have hprod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr h25
    have h17 : ¬ (17:ℤ) ∣ a+b := fun h => SeventeenRamifiedLocal.ramified_odd hg he h h2
    obtain ⟨u,hu⟩ := sum_is_fifth (by decide : Odd 17) hab
      (h17prime.coprime_iff_not_dvd.mpr h17).symm he
    have hsum : (a:ZMod 25)+b=(u:ZMod 25)^5 := by
      simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun x : ℤ => (x:ZMod 25)) hu
    constructor
    · exact (show ∀ x y : ZMod 25, 5*(x+y)≠0 → x*y=0 → x=0 ∨ y=0 by decide +kernel)
        a b hn (by simpa using hprod)
    · rw [hsum] at hn ⊢
      exact (show ∀ x : ZMod 25, 5*x^5≠0 → (x^5)^4=1 by decide +kernel) _ hn
  · simp only [ite_false,h2]
    obtain ⟨h5,hs⟩ := (disk_divisibility hg he).2 h2
    have ha : ¬ (5:ℤ) ∣ a := fun h => h5 (dvd_mul_of_dvd_left h _)
    have h25 := (by decide : (25:ℤ) ∣ 3125).trans hs
    refine ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr h25,?_⟩
    by_cases h17 : (17:ℤ) ∣ a+b
    · simp only [ite_true,h17]
      obtain ⟨_,w,hw⟩ := SeventeenRamifiedSieve.untwisted hg he h17 h2
      have r := odd_fourth (g:=1) (w:=w) h25 (by simpa) (by simpa [d,t] using hw.symm)
      simpa using r
    · simp only [ite_false,h17]
      obtain ⟨w,hw⟩ := SeventeenOddTangent.numerator hg he h17 h2
      have r := odd_fourth (g:=17) (w:=w) h25
        (fun h => (hp.dvd_mul.mp h).elim (by decide) ha) (by simpa using hw)
      simpa using r

end Proofs.Beal.SeventeenFiveDisks
