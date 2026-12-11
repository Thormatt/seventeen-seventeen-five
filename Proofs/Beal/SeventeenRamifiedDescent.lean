module

public import Proofs.Beal.SeventeenGlobalUnits
import Mathlib.Tactic.NormNum.Prime

/-! # The ramified exponent-17 descent -/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedDescent

open NumberField SeventeenTraceField SeventeenUnitSieve SeventeenFactorDescent

private theorem sum_coprime_product {R : Type*} [CommRing R] {a b : R}
    (hab : IsCoprime a b) : IsCoprime (a+b) (a*b) :=
  IsCoprime.mul_right (by simpa using hab.symm.mul_add_left_left 1)
    (by simpa [add_comm] using hab.mul_add_left_left 1)

/-- Expand the cofactor in powers of the square of the sum of the bases. -/
private theorem cofactor_expansion (a b : ℤ) :
    ∃ h : ℤ, cofactor (a^2+b^2) (a*b) = 17*(a*b)^8 + (a+b)^2*h := by
  let x := (a+b)^2
  let y := a*b
  refine ⟨x^7-17*y*x^6+119*y^2*x^5-442*y^3*x^4+935*y^4*x^3-1122*y^5*x^2+
    714*y^6*x-204*y^7,?_⟩
  dsimp [cofactor,x,y]
  ring

/-- The exceptional factor 17 occurs once in the cofactor. The signed
integer fifth roots determine the sum and the original right-hand base. -/
theorem integer_descent {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) :
    ∃ u v : ℤ, a+b=17^4*u^5 ∧ cofactor (a^2+b^2) (a*b)=17*v^5 ∧
      c=17*u*v ∧ IsCoprime (17*(a+b)) v := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨h,hh⟩ := cofactor_expansion a b
  let V := (a*b)^8+(a+b)*(k*h)
  have hV : cofactor (a^2+b^2) (a*b)=17*V := by
    rw [hh]
    dsimp [V]
    rw [hk]
    ring
  have hcop : IsCoprime (a+b) V := by
    simpa only [V,mul_comm (k*h) (a+b)] using ((sum_coprime_product (coprime_inputs hg he)).pow_right (n := 8)).add_mul_right_right (k*h)
  have hcop' : IsCoprime (17*(a+b)) V :=
    (hcop.of_isCoprime_of_dvd_left ⟨k,hk⟩).mul_left hcop
  have hprod : (17*(a+b))*V=c^5 := by
    rw [← he, ← factor_sum, hV]
    ring
  obtain ⟨⟨z,hz⟩,v,hv⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop' (by decide : Odd 5) hprod
  have hp : Prime (17:ℤ) := by norm_num
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (show (17:ℤ) ∣ z^5 from ⟨a+b,hz.symm⟩)
  have hs' : a+b=17^4*u^5 := by rw [hu,mul_pow] at hz; linarith
  refine ⟨u,v,hs',by rw [hV,hv],?_,hcop'.of_isCoprime_of_dvd_right (hv ▸ dvd_pow_self _ (by decide : 5≠0))⟩
  apply (show Odd 5 by decide).pow_injective
  change c^5=(17*u*v)^5
  rw [← hprod,hz,hu,hv,mul_pow (17*u) v]

abbrev O := 𝓞 K

/-- The quotient 17/(2−t) is integral. -/
def complement {R : Type*} [CommRing R] (t : R) :=
  t^7+3*t^6-t^5-8*t^4-t^3+8*t^2+6*t+8

theorem complement_spec {R : Type*} [CommRing R] {t : R} (ht : traceRelation t=0) :
    (2-t)*complement t=17 := by
  unfold complement
  unfold traceRelation at ht
  linear_combination -ht

/-- Extract the normalized factor using only coprimality and the derivative
identity. This avoids dividing in a residue ring at the ramified prime. -/
private theorem normalized_factor {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {t a b k v : R} (ht : traceRelation t=0) (hab : IsCoprime a b)
    (hv : v ≠ 0) (hs : a+b=17*k) (hq : cofactor (a^2+b^2) (a*b)=17*v^5) :
    ∃ E : R, let G := -a*b+17*complement t*k^2
             G*E=v^5 ∧ IsCoprime G E := by
  let G := -a*b+17*complement t*k^2
  let L := a^2+b^2+t*(a*b)
  have hδ := complement_spec ht
  have hL : L = (2-t)*G := by
    dsimp [L,G]
    linear_combination (a+b+17*k)*hs - 17*k^2*hδ
  have h17ab := (sum_coprime_product hab).of_isCoprime_of_dvd_left (show (17:R) ∣ a+b from ⟨k,hs⟩)
  have g17 : IsCoprime G 17 := by
    convert (h17ab.symm.neg_left.add_mul_left_left (complement t*k^2)) using 1
    dsimp [G]
    ring
  have lab : IsCoprime L (a*b) := by
    apply IsCoprime.mul_right
    · convert hab.symm.pow_left (m := 2) |>.add_mul_left_left (a+t*b) using 1
      dsimp [L]; ring
    · convert hab.pow_left (m := 2) |>.add_mul_left_left (b+t*a) using 1
      dsimp [L]; ring
  have gab := lab.of_isCoprime_of_dvd_left (show G ∣ L from ⟨2-t,by rw [hL,mul_comm]⟩)
  obtain ⟨H,hH⟩ := separate ht (a^2+b^2) (a*b)
  let D := -traceDerivative t*(a*b)^7+L*H
  have hLD : L*D=17*v^5 := hH.symm.trans hq
  have hGD : G*((2-t)*D)=17*v^5 := by rw [← hLD,hL]; ring
  have gn : G ≠ 0 := by
    intro hz
    have hvz : (17:R)*v^5=0 := by rw [← hGD,hz,zero_mul]
    exact (mul_ne_zero (by norm_num : (17:R) ≠ 0) (pow_ne_zero 5 hv)) hvz
  obtain ⟨E,hE⟩ := g17.dvd_of_dvd_mul_left (show G ∣ 17*v^5 from ⟨_,hGD.symm⟩)
  have hcancel : (2-t)*D=17*E := by
    apply mul_left_cancel₀ gn
    rw [hGD,hE]
    ring
  have gl : IsCoprime G D := by
    have hp := (g17.of_isCoprime_of_dvd_right (derivative_dvd ht)).neg_right
    convert (hp.mul_right (gab.pow_right (n := 7))).add_mul_left_right ((2-t)*H) using 1
    dsimp [D]; rw [hL]; ring
  exact ⟨E,hE.symm,((g17.of_isCoprime_of_dvd_right ⟨_,hδ.symm⟩).mul_right gl).of_isCoprime_of_dvd_right
    (show E ∣ (2-t)*D from ⟨17,by rw [hcancel,mul_comm]⟩)⟩

/-- Divide the quadratic factor by 2−t in the ring of integers. Its
remaining ideal is a fifth power, giving an explicit circular-unit twist. -/
theorem represented_normalized_factor {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^17+b^17=c^5) (hs : (17:ℤ) ∣ a+b) :
    ∃ (G : O) (e : SeventeenSplitClasses.Word) (w : O),
      (a:O)^2+(b:O)^2+integralTrace*(a*b)=(2-integralTrace)*G ∧
      G=(∏ i, circular integralTrace i ^ (e i).val)*w^5 := by
  let : IsPrincipalIdealRing O := classNumber_eq_one_iff.mp SeventeenBaseClassNumber.base_class_number
  obtain ⟨u,v,_,hv,_,hcop⟩ := integer_descent hg he hs
  have hv0 : v ≠ 0 := by
    intro hz
    have hu := hcop.of_isCoprime_of_dvd_left (dvd_mul_right (17:ℤ) (a+b))
    rw [hz,isCoprime_zero_right] at hu
    exact (show Prime (17:ℤ) by norm_num).not_isUnit hu
  obtain ⟨k,hk⟩ := hs
  let f := Int.castRingHom O
  have hab := (coprime_inputs hg he).map f
  have hk' : (a:O)+b=17*(k:O) := by exact_mod_cast hk
  have hv' : cofactor ((a:O)^2+(b:O)^2) ((a:O)*b) = 17*(v:O)^5 := by
    unfold cofactor at hv ⊢
    exact_mod_cast hv
  obtain ⟨E,hE,hC⟩ := normalized_factor (t := integralTrace) (a := f a) (b := f b)
    (k := f k) (v := f v) trace_is_root hab (by change (v:O) ≠ 0; exact_mod_cast hv0) hk' hv'
  obtain ⟨w,ε,hε⟩ := exists_associated_pow_of_mul_eq_pow' hC hE
  obtain ⟨e,z,hz⟩ := SeventeenGlobalUnits.unit_representatives ε
  refine ⟨-((a:ℤ):O)*b+17*complement integralTrace*(k:O)^2,e,(z:O)*w,?_,?_⟩
  · linear_combination ((a:O)+b+17*(k:O))*hk' -
      17*(k:O)^2*(complement_spec trace_is_root)
  · rw [hz] at hε
    have h := hε.symm
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_prod,
      SeventeenGlobalUnits.coe_explicitUnit] at h
    rw [mul_pow]
    convert h using 1
    ring

end Proofs.Beal.SeventeenRamifiedDescent
