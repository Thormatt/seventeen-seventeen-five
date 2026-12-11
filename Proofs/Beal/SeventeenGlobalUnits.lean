module

public import Proofs.Beal.SeventeenSplitClasses
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # The seven fifth-power unit classes in the real octic field -/

@[expose] public section
namespace Proofs.Beal.SeventeenGlobalUnits

open NumberField SeventeenTraceField SeventeenUnitSieve SeventeenReduction SeventeenSplitClasses

open NumberField.InfinitePlace

abbrev U := (𝓞 K)ˣ

def inverse {R : Type*} [CommRing R] (t : R) (i : Fin 7) : R :=
  ([-t^7+6*t^5-10*t^3+4*t, t^7-7*t^5+t^4+14*t^3-4*t^2-6*t+2,
    -t^6+6*t^4-10*t^2+4, t^7-6*t^5+9*t^3+t^2-2*t-1,
    t^6-6*t^4+9*t^2-1, t^7-7*t^5+15*t^3-10*t+1, -t^4+4*t^2-2] : List R).get i

theorem inverse_spec {R : Type*} [CommRing R] (t : R) (h : traceRelation t = 0)
    (i : Fin 7) : circular t i * inverse t i = 1 := by
  unfold traceRelation at h
  fin_cases i <;> simp [circular, inverse]
  · linear_combination (t^6-5*t^4+6*t^2-1)*h
  · linear_combination h
  · linear_combination (t^4-4*t^2+3)*h
  · linear_combination t*h
  · linear_combination (-t^3+3*t)*h
  · linear_combination (t^2-2)*h
  · linear_combination h

noncomputable def explicitUnit (i : Fin 7) : U :=
  Units.mkOfMulEqOne (circular integralTrace i) (inverse integralTrace i) (inverse_spec _ trace_is_root i)

@[simp] theorem coe_explicitUnit (i : Fin 7) : (explicitUnit i : 𝓞 K) = circular integralTrace i := rfl

theorem unitRank : Units.rank K = 7 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank, degree_real]

/-- A torsion unit at a real place has order at most two. -/
private theorem torsion_fifth (x : Units.torsion K) : (x : U)^5 = (x : U) := by
  have hr : InfinitePlace.nrRealPlaces K = 8 := (IsTotallyReal.finrank (K := K)).symm.trans degree_real
  have bound : orderOf (x : U) ≤ 2 := by
    by_contra! hc
    have heq : orderOf (x.1 : K) = orderOf (x : U) :=
      (orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom (RingOfIntegers.coe_injective (K := K))
        ((x : U) : 𝓞 K)).trans orderOf_units
    rw [← heq] at hc
    have := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : K))
    omega
  have hp : 0 < orderOf (x : U) := orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)
  have hd : orderOf (x : U) ∣ 4 := by interval_cases h : orderOf (x : U) <;> decide
  have h4 := (orderOf_dvd_iff_pow_eq_one).mp hd
  rw [show (5 : ℕ) = 4+1 by decide, pow_succ, h4, one_mul]

private abbrev CoordSpace := Fin (Units.rank K) → ZMod 5

private abbrev DirichletData :=
  Units.torsion K × (Fin (Units.rank K) → ℤ)

private noncomputable def expansion (u : U) : DirichletData :=
  (Units.exist_unique_eq_mul_prod K u).exists.choose

private theorem expansion_spec (u : U) :
    u = (expansion u).1 * ∏ i, Units.fundSystem K i ^ (expansion u).2 i :=
  (Units.exist_unique_eq_mul_prod K u).exists.choose_spec

private theorem expansion_one : expansion 1 = (1, 0) :=
  (Units.exist_unique_eq_mul_prod K 1).unique (expansion_spec 1) (by simp)

private theorem expansion_mul (u v : U) :
    expansion (u*v) = ((expansion u).1 * (expansion v).1, (expansion u).2 + (expansion v).2) := by
  apply (Units.exist_unique_eq_mul_prod K (u*v)).unique (expansion_spec (u*v))
  calc
    u*v = ((expansion u).1 * ∏ i, Units.fundSystem K i ^ (expansion u).2 i) *
        ((expansion v).1 * ∏ i, Units.fundSystem K i ^ (expansion v).2 i) :=
      congrArg₂ (· * ·) (expansion_spec u) (expansion_spec v)
    _ = _ := by simp only [Subgroup.coe_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; ac_rfl

/-- Dirichlet exponents reduced componentwise modulo five. -/
private noncomputable def log5 : Additive U →+ CoordSpace where
  toFun x j := ((expansion x.toMul).2 j : ZMod 5)
  map_zero' := by ext j; simp [expansion_one]
  map_add' x y := by ext j; simp [toMul_add, expansion_mul]

private theorem ker_log5 (u : U) (h : log5 (Additive.ofMul u) = 0) :
    ∃ w : U, u = w^5 := by
  let ζ := (expansion u).1
  let m := (expansion u).2
  have hu : u = (ζ : U) * ∏ i, Units.fundSystem K i ^ (m i) := expansion_spec u
  have hd (j) : (5 : ℤ) ∣ m j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h j)
  have ht := torsion_fifth ζ
  refine ⟨ζ * ∏ j, Units.fundSystem K j ^ (m j / 5), ?_⟩
  rw [mul_pow, ht, ← Finset.prod_pow]
  conv_lhs => rw [hu]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast, ← zpow_mul]
  exact congrArg (fun n : ℤ => Units.fundSystem K j ^ n) (Int.ediv_mul_cancel (hd j)).symm

private abbrev CoeffSpace := Fin 7 → ZMod 5

private noncomputable def word (e : CoeffSpace) : U := ∏ i, explicitUnit i ^ (e i).val

private noncomputable def matrix (e : CoeffSpace) : CoordSpace :=
  fun j => ∑ i, e i * log5 (Additive.ofMul (explicitUnit i)) j

private theorem log_word (e : CoeffSpace) : log5 (Additive.ofMul (word e)) = matrix e := by
  ext j
  simp only [word, matrix, ofMul_prod, ofMul_pow, map_sum, map_nsmul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (e i).val • (log5 (Additive.ofMul (explicitUnit i)) j) = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Seven independent fifth-power classes span the global unit classes of the real octic field. -/
private theorem spans (independent : ∀ e : Word,
    (∃ w : U, (∏ j, explicitUnit j ^ (e j).val) = w ^ 5) → ∀ j, e j = 0) (u : U) :
    ∃ (e : Word) (w : U), u = (∏ j, explicitUnit j ^ (e j).val) * w ^ 5 := by
  classical
  have inj : Function.Injective matrix := by
    intro e f hef
    have hs : matrix (e - f) = 0 := by
      funext j
      change (∑ i, (e i - f i) * _) = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hef j)
    have hw := ker_log5 (word (e-f)) ((log_word _).trans hs)
    have he := independent (e-f) hw
    funext i
    exact sub_eq_zero.mp (he i)
  have surj : Function.Surjective matrix := by
    apply ((Fintype.bijective_iff_injective_and_card matrix).mpr ⟨inj, ?_⟩).surjective
    simp [CoeffSpace, CoordSpace, unitRank]
  obtain ⟨e, he⟩ := surj (log5 (Additive.ofMul u))
  have hd : log5 (Additive.ofMul (u / word e)) = 0 := by
    rw [ofMul_div, map_sub, log_word, he, sub_self]
  obtain ⟨w, hw⟩ := ker_log5 _ hd
  refine ⟨e, w, ?_⟩
  exact ((div_eq_iff_eq_mul).mp hw).trans (mul_comm _ _)

/-- Every integral unit is a unique word modulo fifth powers as detected at 101.
Here only the existence of a representative is needed. -/
theorem unit_representatives (u : U) :
    ∃ (e : Word) (w : U), u = (∏ i, explicitUnit i ^ (e i).val) * w^5 := by
  apply spans _ u
  rintro e ⟨w,hw⟩
  have hh : (∏ i, circular integralTrace i ^ (e i).val) * ((↑(w⁻¹) : 𝓞 K))^5 = 1 := by
    have h := congrArg (fun v : U => (v : 𝓞 K)) (show
      (∏ i, explicitUnit i ^ (e i).val) * (w⁻¹)^5 = 1 by rw [hw, inv_pow, mul_inv_cancel])
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_one, coe_explicitUnit]
      using h
  have ha := integral_admissible trace trace_roots (a := 0) (b := 1)
    (⟨0,1,by ring⟩ : IsCoprime (0:ℤ) 1) e ((w⁻¹ : U) : 𝓞 K) (by simpa using hh.symm)
  exact fun i => congrFun (independent_at_one e (by simpa using ha)) i

/-- Express the selected factor of a primitive integer solution with explicit
unit representatives and an integral fifth root. -/
theorem represented_factor {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) :
    IsCoprime a b ∧ ∃ (e : Word) (z : 𝓞 K),
      (a : 𝓞 K)^2 + (b : 𝓞 K)^2 + integralTrace*(a*b) =
        (∏ i, circular integralTrace i ^ (e i).val)*z^5 := by
  have hd : (Int.gcd a b : ℤ) ∣ c^5 := he ▸
    dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self _ (by decide : 17 ≠ 0)))
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_right.isUnit_of_dvd hd
  have hab := Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
      (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu)))
  obtain ⟨ε,w,hw⟩ := SeventeenFactorDescent.integer_factor hg he h17
  obtain ⟨e,v,hv⟩ := unit_representatives ε
  have hh : (a : 𝓞 K)^2+(b : 𝓞 K)^2+integralTrace*(a*b) =
      (∏ i, circular integralTrace i ^ (e i).val) * ((v : 𝓞 K)*w)^5 := by
    rw [hw,hv]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, mul_pow, mul_assoc]
    rfl
  exact ⟨hab,e,_,hh⟩

/-- A genuine primitive solution away from 17 must meet one of three
simultaneous divisibility conditions at 101 and 271. -/
theorem primitive_alternatives {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17 : ℤ) ∣ a+b) :
    (27371 : ℤ) ∣ a*b ∨ (27371 : ℤ) ∣ a-b ∨ (27371 : ℤ) ∣ a+b := by
  obtain ⟨hab,e,w,hw⟩ := represented_factor hg he h17
  rcases integer_word_classes hab e w hw with h | h | h
  · exact Or.inl h.2
  · exact Or.inr (.inl h.2)
  · exact Or.inr (.inr h.2)

end Proofs.Beal.SeventeenGlobalUnits
