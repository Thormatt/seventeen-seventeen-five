module

public import Proofs.Beal.SeventeenConductorSupport
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # The fifth root of the principal ideal of a descent ratio -/

@[expose] public section
namespace Proofs.Beal.SeventeenDescentIdeal

open NumberField IsDedekindDomain SeventeenConductorSupport FractionalIdeal
open scoped nonZeroDivisors

abbrev FI := FractionalIdeal O⁰ E

/-- Multiplicative valuations record the negative of the ideal exponent. -/
theorem principal_count (p : HeightOneSpectrum O) {x : E} (hx : x ≠ 0) :
    count E p (spanSingleton O⁰ x) = -WithZero.log (p.valuation E x) := by
  have integral {a : O} (ha : a ≠ 0) :
      count E p (spanSingleton O⁰ (algebraMap O E a)) =
        -WithZero.log (p.valuation E (algebraMap O E a)) := by
    rw [← coeIdeal_span_singleton, count_coeIdeal E p (by simpa using ha),
      p.valuation_of_algebraMap,p.intValuation_if_neg ha,WithZero.log_exp,neg_neg]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective O x
  have hne := div_ne_zero_iff.mp hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := fun h => hne.1 (h ▸ map_zero _)
  rw [map_div₀,map_div₀,WithZero.log_div ((p.valuation E).ne_zero_iff.mpr hne.1)
    ((p.valuation E).ne_zero_iff.mpr hne.2),div_eq_mul_inv,count_mul E p
    (spanSingleton_ne_zero_iff.mpr hne.1) (inv_ne_zero (spanSingleton_ne_zero_iff.mpr hne.2)),
    count_inv,integral ha,integral hb']
  abel

/-- An ideal with all exponents divisible by five has a unique fifth root,
even when some exponents are negative. -/
theorem ideal_fifth_root {I : FI} (hI : I ≠ 0)
    (h : ∀ p : HeightOneSpectrum O, (5:ℤ) ∣ count E p I) :
    ∃! J : FI, J^5=I := by
  classical
  let e (p : HeightOneSpectrum O) := count E p I / 5
  let f (p : HeightOneSpectrum O) := (p.asIdeal : FI) ^ e p
  have finite : (Function.mulSupport f).Finite := by
    have hh := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
    apply hh.subset
    intro p hp hc
    exact hp (by simp [f,e,hc])
  refine ⟨∏ᶠ p, f p,?_,?_⟩
  · change (∏ᶠ p, f p)^5 = I
    rw [finprod_pow finite,← finprod_heightOneSpectrum_factorization' E hI]
    apply finprod_congr
    intro p
    change ((p.asIdeal : FI)^e p)^5 = _
    rw [← zpow_natCast,← zpow_mul]
    exact congrArg _ (Int.ediv_mul_cancel (h p))
  · intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ; exact hI hJ.symm
    rw [← finprod_heightOneSpectrum_factorization' E hJ0]
    apply finprod_congr
    intro p
    have H := congrArg (count E p) hJ
    rw [count_pow] at H
    change (p.asIdeal : FI)^count E p J = (p.asIdeal : FI)^(count E p I/5)
    rw [← H]
    congr 1
    omega

/-- The root class has order dividing five. It vanishes exactly when the
original field element is a unit times a fifth power. -/
theorem root_class {x : E} {I : FIˣ} (hI : (I : FI)^5=spanSingleton O⁰ x) :
    (ClassGroup.mk E I)^5=1 ∧
    (ClassGroup.mk E I=1 ↔ ∃ (ε : Oˣ) (y : E), x = (ε : O) • y^5) := by
  have hp : (ClassGroup.mk E I)^5=1 := by
    rw [← map_pow,ClassGroup.mk_eq_one_iff]
    apply (FractionalIdeal.isPrincipal_iff _).mpr
    exact ⟨x,hI⟩
  refine ⟨hp,?_⟩
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff]
  constructor
  · rintro ⟨y,hy⟩
    rw [hy,← map_pow] at hI
    obtain ⟨ε,hε⟩ := spanSingleton_eq_spanSingleton.mp hI
    exact ⟨ε,y,hε.symm⟩
  · rintro ⟨ε,y,hy⟩
    have he : spanSingleton O⁰ (y^5)=spanSingleton O⁰ x :=
      spanSingleton_eq_spanSingleton.mpr ⟨ε,hy.symm⟩
    have hroot : (spanSingleton O⁰ y)^5=spanSingleton O⁰ x := (map_pow (spanSingleton O⁰) y 5).symm.trans he
    have hnon : spanSingleton O⁰ x ≠ 0 := hI ▸ pow_ne_zero _ I.ne_zero
    have hd (p : HeightOneSpectrum O) : (5:ℤ) ∣ count E p (spanSingleton O⁰ x) := by
      rw [← hI,count_pow]
      exact dvd_mul_right _ _
    obtain ⟨_,_,unique⟩ := ideal_fifth_root hnon hd
    exact ⟨y,(unique I hI).trans (unique _ hroot).symm⟩

open Polynomial SeventeenKummerEvaluation

/-- For the actual reduced-divisor descent values a unique ideal fifth root
exists, with exactly the class-group obstruction described in `root_class`. -/
theorem descent_ideal (t : Twist) {u v : E[X]} (hu : u.Monic) (hd : u.natDegree ≤ 2)
    (ju : u.map j.toRingHom = u) (jv : v.map j.toRingHom = v)
    (h : u ∣ X^5+C ((branch t)^2)-v^2) :
    let x := value u v (branch t)/value u v (-branch t)
    ∃! I : FI, I^5=spanSingleton O⁰ x := by
  dsimp only
  have hprod := product_eq_fifth hu (branch t) h
  have hpair := mul_ne_zero_iff.mp
    (hprod ▸ pow_ne_zero 5 (mul_ne_zero (pow_ne_zero _ (by norm_num)) (avoids_branch t jv h)))
  have hx := div_ne_zero hpair.1 hpair.2
  apply ideal_fifth_root (spanSingleton_ne_zero_iff.mpr hx)
  intro p
  rw [principal_count p hx]
  exact dvd_neg.mpr (all_prime_orders t hu hd ju jv h p)

private theorem induced_on_field (x : E) :
    IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) jO x = j x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O x
  rw [map_div₀,map_div₀,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- The actual ideal root is carried to its inverse. Thus only the negative
part of the five-torsion in the class group can obstruct descent to a unit. -/
theorem root_anti_invariant {x : E} (hx : j x = x⁻¹) {I : FI} (hI : I^5=spanSingleton O⁰ x) :
    FractionalIdeal.ringEquivOfRingEquiv E E jO I = I⁻¹ := by
  by_cases hzero : I=0
  · simp [hzero]
  let σ := FractionalIdeal.ringEquivOfRingEquiv E E jO
  have hprod : (I * σ I)^5=1 := by
    rw [mul_pow,← map_pow,hI]
    dsimp only [σ]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,induced_on_field,hx,←map_mul,
      mul_inv_cancel₀ (fun H => hzero (by simpa [H] using hI)),map_one]
  obtain ⟨_,_,unique⟩ := ideal_fifth_root (I:=(1:FI)) one_ne_zero
    (by intro p; simp [count_one])
  apply eq_inv_of_mul_eq_one_right
  exact (unique _ hprod).trans (unique 1 (one_pow 5)).symm

theorem conjugate_ratio (t : Twist) {u v : E[X]} (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v) :
    let x := value u v (branch t)/value u v (-branch t)
    j x = x⁻¹ := by
  dsimp only
  have H (b : E) : j (value u v b)=value u v (j b) := by
    change j.toRingHom (value u v b)=_
    rw [value_map,ju,jv]
    rfl
  rw [map_div₀,H,H,map_neg,j_branch,neg_neg,inv_div]

end Proofs.Beal.SeventeenDescentIdeal
