module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Evaluating the cyclic fifth-power descent on the exponent-17 quintics -/

@[expose] public section
namespace Proofs.Beal.SeventeenKummerEvaluation

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Product of Y−B over the finite positive part of a divisor represented
by the monic polynomial u and ordinate polynomial v. -/
noncomputable def value (u v : K[X]) (B : K) : K := resultant u (v-C B)

private theorem mapped_resultant {L : Type*} [Field L] (ι : K →+* L) (u v : K[X]) :
    ι (resultant u v) = resultant (u.map ι) (v.map ι) := by
  change ι (resultant u v u.natDegree v.natDegree) = _
  rw [← resultant_map_map]
  simp only [natDegree_map_eq_of_injective ι.injective]

theorem value_map {L : Type*} [Field L] (ι : K →+* L) (u v : K[X]) (B : K) :
    ι (value u v B) = value (u.map ι) (v.map ι) (ι B) := by
  rw [value,value,mapped_resultant,Polynomial.map_sub,map_C]

theorem value_on_split (u v : K[X]) (hu : u.Monic) (hs : u.Splits) (B : K) :
    value u v B = (u.roots.map (fun r => v.eval r-B)).prod := by
  unfold value
  rw [resultant_eq_prod_eval _ _ _ le_rfl hs, hu.leadingCoeff,one_pow,one_mul]
  simp only [eval_sub,eval_C]

/-- The exact norm of the representative is a fifth power, including at
a double root of a Mumford polynomial. -/
theorem product_eq_fifth {u v : K[X]} (hu : u.Monic) (B : K)
    (h : u ∣ X^5+C (B^2)-v^2) :
    value u v B * value u v (-B) = ((-1:K)^u.natDegree * u.coeff 0)^5 := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  suffices hh : value u v B * value u v (-B) = resultant u (X^5) by
    rw [hh]
    change u.resultant (X^5) u.natDegree (natDegree ((X:K[X])^5))=_
    rw [natDegree_X_pow,resultant_X_pow_right _ _ _ le_rfl,mul_pow,pow_mul]
  apply ι.injective
  let U := u.map ι
  let V := v.map ι
  have hm := hu.map ι
  have hs := IsAlgClosed.splits U
  have hd : U ∣ X^5+C ((ι B)^2)-V^2 := by
    simpa [U,V,ι] using Polynomial.map_dvd ι h
  rw [map_mul,value_map,value_map,map_neg,mapped_resultant,Polynomial.map_pow,map_X]
  rw [value_on_split _ _ hm hs,value_on_split _ _ hm hs,resultant_eq_prod_eval _ _ _ le_rfl hs,
    hm.leadingCoeff,one_pow,one_mul,←Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro r hr
  have hv := eval_eq_zero_of_dvd_of_eval_eq_zero hd ((mem_roots hm.ne_zero).mp hr)
  simp only [eval_sub,eval_pow,eval_X,eval_add,eval_C] at hv ⊢
  change (V.eval r-ι B)*(V.eval r- -ι B)=r^5
  linear_combination -hv

/-- A base-field nonsquare constant excludes both finite branch points from
a divisor in Mumford form, even if its two points are conjugate. -/
theorem constant_ne_zero {u v : K[X]} {d : K} (hd : ∀ y : K, y^2 ≠ d)
    (h : u ∣ X^5+C d-v^2) : u.coeff 0 ≠ 0 := by
  intro hz
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero h (by simpa only [←coeff_zero_eq_eval_zero] using hz : u.eval 0=0)
  simp only [eval_sub,eval_add,eval_pow,eval_X,eval_C,zero_pow (by decide : 5≠0),zero_add] at he
  exact hd (v.eval 0) (sub_eq_zero.mp he).symm

/-- Passing to the ratio leaves the kernel of the Kummer test unchanged. -/
theorem ratio_fifth_iff {a b c : K} (hc : c≠0) (h : a*b=c^5) :
    (∃ r : K, a/b=r^5) ↔ ∃ s : K, a=s^5 := by
  have hab : a*b≠0 := h ▸ pow_ne_zero 5 hc
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  constructor
  · rintro ⟨r,hr⟩
    have h2 : a^2=(r*c)^5 := by
      rw [mul_pow,←h,←hr]; field_simp
    refine ⟨(r*c)^3/a,?_⟩
    rw [div_pow,←pow_mul,show 3*5=5*3 by decide,pow_mul,←h2]
    field_simp
  · rintro ⟨s,hs⟩
    refine ⟨s^2/c,?_⟩
    rw [div_pow,←h,←pow_mul,show 2*5=5*2 by decide,pow_mul,←hs]
    field_simp

/-- For an actual affine point the valuation of the ratio is one of three
explicit fifth powers whenever 2B is a valuation unit. -/
theorem point_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {x y B : K} (h : y^2=x^5+B^2) (hx : x≠0) (good : V (2*B)=1) :
    V ((y-B)/(y+B))=1 ∨ V ((y-B)/(y+B))=(V x)^5 ∨ V ((y-B)/(y+B))=((V x)⁻¹)^5 := by
  have hp : (y-B)*(y+B)=x^5 := by linear_combination h
  have hn : (y-B)*(y+B)≠0 := hp ▸ pow_ne_zero 5 hx
  have hden : V (y+B)≠0 := V.ne_zero_iff.mpr (right_ne_zero_of_mul hn)
  have hm : V (y-B)*V (y+B)=(V x)^5 := by rw [←map_mul,hp,map_pow]
  have hd : V ((y+B)-(y-B))=1 := by convert good using 2; ring
  rw [map_div₀]
  rcases lt_trichotomy (V (y-B)) (V (y+B)) with lt|eq|gt
  · have hh : V (y+B)=1 := (V.map_sub_eq_of_lt_left lt).symm.trans hd
    exact Or.inr (Or.inl (by simpa [hh] using hm))
  · exact Or.inl (by rw [eq,div_self hden])
  · have hh : V (y-B)=1 := (V.map_sub_eq_of_lt_right gt).symm.trans hd
    exact Or.inr (Or.inr (by rw [hh,one_div,inv_pow,←hm,hh,one_mul]))

/-- The split ratio has fifth-power valuation at every good place. Multiplicity
of a root is retained by the multiset product. -/
theorem divisor_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {u v : K[X]} (hu : u.Monic) (hs : u.Splits) {B : K}
    (h : u ∣ X^5+C (B^2)-v^2) (h0 : u.coeff 0≠0) (good : V (2*B)=1) :
    ∃ γ : Γ, V (value u v B/value u v (-B))=γ^5 := by
  classical
  rw [value_on_split _ _ hu hs,value_on_split _ _ hu hs,←Multiset.prod_map_div]
  let f := fun r : K => v.eval r
  have he (r : K) (hr : r∈u.roots) :
      ∃ γ : Γ, V ((f r-B)/(f r- -B))=γ^5 := by
    have hr' := (mem_roots hu.ne_zero).mp hr
    have hcurve := eval_eq_zero_of_dvd_of_eval_eq_zero h hr'
    have hx : r≠0 := fun hz => h0 (by simpa only [IsRoot.def,hz,←coeff_zero_eq_eval_zero] using hr')
    simp only [eval_sub,eval_add,eval_pow,eval_X,eval_C] at hcurve
    have H := point_valuation V (y:=f r) (B:=B) (x:=r)
      (sub_eq_zero.mp hcurve).symm hx good
    simp only [sub_neg_eq_add]
    rcases H with h1 | h2 | h3
    · exact ⟨1,by simpa using h1⟩
    · exact ⟨V r,h2⟩
    · exact ⟨(V r)⁻¹,h3⟩
  suffices H : ∀ s : Multiset K, (∀ r∈s, ∃ γ : Γ, V ((f r-B)/(f r- -B))=γ^5) →
      ∃ γ : Γ, V ((s.map fun r => (f r-B)/(f r- -B)).prod)=γ^5 from H _ he
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨1,by simp⟩
  | cons r s ih =>
    intro H
    obtain ⟨a,ha⟩ := H r (by simp)
    obtain ⟨b,hb⟩ := ih (fun t ht => H t (Multiset.mem_cons_of_mem ht))
    exact ⟨a*b,by simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,ha,hb,mul_pow]⟩

/-- In characteristic zero even a repeated-root quadratic splits over a
field of degree at most two. The action on its distinct roots is faithful. -/
theorem splitting_degree [CharZero K] (u : K[X]) (hd : u.natDegree≤2) :
    Module.finrank K u.SplittingField≤2 := by
  classical
  let L := u.SplittingField
  let : IsGalois K L := IsGalois.mk
  let : Fact ((u.map (algebraMap K L)).Splits) := ⟨SplittingField.splits _⟩
  rw [←IsGalois.card_aut_eq_finrank]
  change Nat.card u.Gal≤2
  calc
    _ ≤ Nat.card (Equiv.Perm (u.rootSet L)) :=
      Nat.card_le_card_of_injective _ (Gal.galActionHom_injective u L)
    _ = (u.rootSet L).ncard.factorial := by rw [Nat.card_perm,Nat.card_coe_set_eq]
    _ ≤ (2:ℕ).factorial := Nat.factorial_le ((u.ncard_rootSet_le L).trans hd)
    _ = 2 := by decide

open IsDedekindDomain NumberField

/-- The order condition descends to the actual field of the ratio. Passing
to the splitting field costs a ramification index at most two. -/
theorem divisor_order [NumberField K] {u v : K[X]} (hu : u.Monic) (hd : u.natDegree≤2)
    {B : K} (h : u ∣ X^5+C (B^2)-v^2) (h0 : u.coeff 0 ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) (good : p.valuation K (2*B)=1) :
    (5:ℤ) ∣ WithZero.log (p.valuation K (value u v B/value u v (-B))) := by
  classical
  let L := u.SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  let : IsGalois K L := IsGalois.mk
  let ι := algebraMap K L
  let G := L ≃ₐ[K] L
  have : IsGaloisGroup G (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  obtain ⟨q,hmax,hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p.asIdeal
  let w : HeightOneSpectrum (𝓞 L) := ⟨q,hmax.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q⟩
  let : w.asIdeal.LiesOver p.asIdeal := hover
  let e := q.ramificationIdx (𝓞 K)
  have he : 0<e := Ideal.ramificationIdx_pos_of_isDedekindDomain' q p.ne_bot
  have he2 : e≤2 := by
    let Q : p.asIdeal.primesOver (𝓞 L) := ⟨q,hmax.isPrime,hover⟩
    let : Fintype (p.asIdeal.primesOver (𝓞 L)) := Fintype.ofFinite _
    calc
      e ≤ q.ramificationIdx (𝓞 K)*q.inertiaDeg (𝓞 K) :=
        Nat.le_mul_of_pos_right _ (q.inertiaDeg_pos (𝓞 K))
      _ ≤ ∑ a : p.asIdeal.primesOver (𝓞 L), a.val.ramificationIdx (𝓞 K)*a.val.inertiaDeg (𝓞 K) :=
        Finset.single_le_sum (f:=fun a : p.asIdeal.primesOver (𝓞 L) =>
          a.val.ramificationIdx (𝓞 K)*a.val.inertiaDeg (𝓞 K)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
      _ = Nat.card G := p.asIdeal.sum_ramification_inertia_eq_card (𝓞 L) (G:=G)
      _ = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
      _ ≤ 2 := splitting_degree u hd
  have H : u.map ι ∣ X^5+C ((ι B)^2)-(v.map ι)^2 := by simpa [ι] using Polynomial.map_dvd ι h
  have H0 : (u.map ι).coeff 0≠0 := by simpa [ι] using h0
  have Hgood : w.valuation L (2*ι B)=1 := by
    have hh := p.valuation_liesOver L w (2*B)
    rw [good,one_pow,map_mul,map_ofNat] at hh
    exact hh.symm
  obtain ⟨γ,hγ⟩ := divisor_valuation (w.valuation L) (hu.map ι) (SplittingField.splits _) H H0 Hgood
  have hratio := p.valuation_liesOver L w (value u v B/value u v (-B))
  rw [map_div₀ (algebraMap K L),value_map,value_map,map_neg,hγ] at hratio
  have hlog := congrArg WithZero.log hratio
  change WithZero.log (_^e) = WithZero.log (γ^5) at hlog
  simp only [WithZero.log_pow,nsmul_eq_mul] at hlog
  have e12 : e=1 ∨ e=2 := by omega
  rcases e12 with h1|h2
  · rw [h1] at hlog; omega
  · rw [h2] at hlog; omega

/-- The primitive seventeenth root stays away from one at every place
where 17 is a unit. -/
theorem cyclotomic_difference {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z 17) (h17 : V 17=1) :
    V z=1 ∧ V (1-z)=1 := by
  have hv : V z=1 := (pow_eq_one_iff_of_nonneg zero_le (by decide : 17≠0)).mp
    (by rw [←map_pow,hz.pow_eq_one,map_one])
  refine ⟨hv,le_antisymm (V.map_sub_le (by simp) hv.le) ?_⟩
  have sum : (17:K) = ∑ i ∈ Finset.range 17,
      (1-z)*(∑ j ∈ Finset.range i, z^j) := by
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib,hz.geom_sum_eq_zero (by decide),sub_zero]
    simp
  rw [←h17,sum]
  apply V.map_sum_le
  intro i _
  rw [map_mul]
  apply mul_le_of_le_one_right zero_le
  exact V.map_sum_le (fun j _ => by simp [hv])

/-- The three actual values of B on the exponent-17 curves. Every 2B is
a valuation unit away from 2 and 17, also in extension fields. -/
theorem three_good_constants {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) {z : K} (hz : IsPrimitiveRoot z 17) (h2 : V 2=1) (h17 : V 17=1) :
    let δ := 2-(z+z⁻¹)
    let r := (1+z)/(1-z)
    V (2*(16*17^4*r))=1 ∧ V (2*(δ^3*r/2))=1 ∧ V (2*(17*r/2))=1 := by
  obtain ⟨hv,hm⟩ := cyclotomic_difference V hz h17
  have hp := (cyclotomic_difference V (hz.pow_of_coprime 2 (by decide)) h17).2
  rw [show 1-z^2=(1-z)*(1+z) by ring,map_mul,hm,one_mul] at hp
  have hz0 := hz.ne_zero (by decide : 17≠0)
  have hd : V (2-(z+z⁻¹))=1 := by
    rw [show 2-(z+z⁻¹) = -(1-z)^2/z by field_simp; ring]
    simp [hv,hm]
  have h16 : V 16=1 := by rw [show (16:K)=2^4 by norm_num,map_pow,h2,one_pow]
  simp only [map_div₀,map_mul,map_pow,h2,h17,h16,hd,hp,hm,one_div,inv_one,one_mul,one_pow,and_self]

/-- At a prime fixed by the involution the ratio has valuation one
exactly, including the primes dividing 2B. -/
theorem fixed_prime {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (j : K ≃+* K) (fixed : ∀ x, V (j x)=V x)
    {u v : K[X]} (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    {B : K} (jB : j B = -B) (hn : value u v B≠0) :
    V (value u v B/value u v (-B))=1 := by
  have hj := value_map j.toRingHom u v B
  change j (value u v B)=value (u.map j.toRingHom) (v.map j.toRingHom) (j B) at hj
  rw [ju,jv,jB] at hj
  rw [←hj,map_div₀,fixed,div_self (V.ne_zero_iff.mpr hn)]

end Proofs.Beal.SeventeenKummerEvaluation
