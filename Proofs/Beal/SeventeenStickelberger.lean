module

public import Proofs.Beal.SeventeenDescentIdeal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A Stickelberger certificate for the negative fifth-torsion at conductor 85 -/

@[expose] public section
namespace Proofs.Beal.SeventeenStickelberger

open SeventeenConductorSupport SeventeenDescentIdeal
open scoped BigOperators

abbrev G := (ZMod 85)ˣ

/-- Exponent of complex conjugation on the full conductor-85 field. -/
def conjExponent : G := -1

/-- Coefficient at σₐ of (69−σ₆₉)θ for θ = (1/85)∑ b σ_b⁻¹. -/
def stick (a : G) : ℕ := 69 * ((a⁻¹ : G) : ZMod 85).val / 85

/-- Clearing the denominator 85 gives the integral smoothed coefficient even
at the prime 5 dividing the conductor. -/
theorem smoothing_coefficient : ∀ a : G,
    85 * stick a + (((conjExponent*exponent*a⁻¹ : G) : ZMod 85).val) =
      69 * ((a⁻¹ : G) : ZMod 85).val := by decide +kernel

private def weight (a : G) : ℕ :=
  match (a : ZMod 85).val with
  | 1 | 6 | 9 | 11 => 2
  | 2 | 23 | 29 => 4
  | 3 | 4 | 8 | 12 | 19 => 1
  | 7 | 13 | 18 | 21 | 24 => 3
  | _ => 0

private def delta (g : G) (k : ℕ) (a : G) := if a=g then k else 0

private def projector (a : G) := delta 1 1 a + delta exponent 4 a +
  delta conjExponent 4 a + delta (conjExponent*exponent) 1 a

/- Coefficientwise identity in the group ring over the field of five elements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 30000 in
private theorem coefficients : ∀ a : G,
    (∑ v : G, weight v * stick (v⁻¹ * a)) % 5 = projector a % 5 := by decide +kernel

private theorem exp_mod {A : Type*} [CommGroup A] {y : A} (hy : y^5 = 1) (k : ℕ) :
    y^(k%5) = y^k := by
  conv_rhs => rw [← Nat.mod_add_div k 5,pow_add,pow_mul,hy,one_pow,mul_one]

private theorem product_delta {A : Type*} [CommGroup A] (f : G → A) (g : G) (k : ℕ) :
    ∏ a : G, (f a)^(delta g k a) = (f g)^k := by
  rw [Finset.prod_eq_single g]
  · simp [delta]
  · intro b _ hbg
    simp [delta,hbg]
  · simp

/-- For a fifth-torsion class, the complex norm, j-inversion and
Stickelberger's relation on its conjugates force the class to be trivial. -/
theorem orbit_test {A : Type*} [CommGroup A] (f : G → A)
    (h5 : ∀ a, (f a)^5=1)
    (hc : f conjExponent=(f 1)⁻¹)
    (hj : ∀ a, f (a*exponent)=(f a)⁻¹)
    (hs : ∀ v, ∏ a : G, f (v*a)^stick a = 1) : f 1=1 := by
  have row (v : G) : ∏ a : G, (f a)^(weight v * stick (v⁻¹*a)) = 1 := by
    have H := congrArg (fun y : A => y^(weight v)) (hs v)
    rw [one_pow,← Finset.prod_pow] at H
    have eqprod := Equiv.prod_comp (Equiv.mulLeft v) (fun a : G => (f a)^(weight v * stick (v⁻¹*a)))
    rw [← eqprod]
    change ∏ a : G, f (v*a)^(weight v * stick (v⁻¹*(v*a))) = 1
    simp only [inv_mul_cancel_left]
    simp only [←pow_mul] at H
    simpa only [Nat.mul_comm (weight v)] using H
  have total : ∏ a : G, (f a)^projector a = 1 := by
    calc
      _ = ∏ a : G, (f a)^(∑ v : G, weight v * stick (v⁻¹*a)) := by
        apply Finset.prod_congr rfl
        intro a _
        rw [←exp_mod (h5 a) (projector a),←exp_mod (h5 a) (∑ v : G, _),coefficients]
      _ = ∏ a : G, ∏ v : G, (f a)^(weight v * stick (v⁻¹*a)) := by
        simp only [Finset.prod_pow_eq_pow_sum]
      _ = _ := by rw [Finset.prod_comm]; simp_rw [row]; simp
  simp only [projector,pow_add,Finset.prod_mul_distrib,product_delta,pow_one] at total
  have hj1 := hj 1
  rw [one_mul] at hj1
  rw [hj1,hj,hc,inv_inv] at total
  have hf : (f 1)⁻¹^4 = f 1 := by
    apply mul_left_cancel (a := (f 1)^4)
    rw [←mul_pow,mul_inv_cancel,one_pow,←pow_succ,h5]
  rw [hf] at total
  have four : (f 1)^4 = 1 := by simpa only [pow_succ,pow_zero,one_mul] using total
  calc
    f 1 = (f 1)^4 * f 1 := by rw [four,one_mul]
    _ = (f 1)^5 := (pow_succ _ 4).symm
    _ = 1 := h5 1

open NumberField FractionalIdeal Polynomial
open scoped nonZeroDivisors

noncomputable def sigma (a : G) : E ≃ₐ[ℚ] E :=
  (IsCyclotomicExtension.Rat.galEquivZMod 85 E).symm a

noncomputable def sigmaO (a : G) : O ≃+* O :=
  RingOfIntegers.mapRingEquiv (sigma a).toRingEquiv

noncomputable def onIdeal (a : G) : FI ≃+* FI := FractionalIdeal.ringEquivOfRingEquiv E E (sigmaO a)

noncomputable def onUnitIdeal (a : G) : FIˣ ≃* FIˣ := Units.mapEquiv (onIdeal a).toMulEquiv

private theorem sigmaO_mul (a b : G) : sigmaO (a*b) = (sigmaO b).trans (sigmaO a) := by
  ext v
  change sigma (a*b) _ = sigma a (sigma b _)
  rw [sigma,map_mul]
  rfl

private theorem onUnitIdeal_mul (a b : G) (I : FIˣ) :
    onUnitIdeal (a*b) I = onUnitIdeal a (onUnitIdeal b I) := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv E E (sigmaO (a*b)) _ = _
  rw [sigmaO_mul,FractionalIdeal.ringEquivOfRingEquiv_trans_apply E E E]
  rfl

private theorem onUnitIdeal_one (I : FIˣ) : onUnitIdeal 1 I = I := by
  have h : sigmaO 1 = RingEquiv.refl O := by
    ext v
    change sigma 1 _ = _
    rw [sigma,map_one]
    rfl
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv E E (sigmaO 1) _ = _
  rw [h,FractionalIdeal.ringEquivOfRingEquiv_refl]
  rfl

/-- The actual integral Stickelberger relation on the conductor-85 ideal
classes. Stickelberger's theorem implies this statement for all fractional ideals. -/
def StickelbergerRelation : Prop :=
  ∀ I : FIˣ, ∏ a : G, (ClassGroup.mk E (onUnitIdeal a I))^stick a = 1

/-- The ideal norm down to the maximal real subfield, extended back to E,
is principal when the real field has class number one. -/
def RealNormRelation : Prop :=
  ∀ I : FIˣ, ClassGroup.mk E (onUnitIdeal conjExponent I) = (ClassGroup.mk E I)⁻¹

/-- Given the two classical ideal relations, every descent ratio has an
integral-unit representative modulo fifth powers. -/
theorem unit_representative (hS : StickelbergerRelation) (hR : RealNormRelation)
    (t : Twist) {u v : E[X]} (hu : u.Monic) (hd : u.natDegree ≤ 2)
    (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (h : u ∣ X^5+C ((branch t)^2)-v^2) :
    ∃ (ε : Oˣ) (y : E), SeventeenKummerEvaluation.value u v (branch t) /
      SeventeenKummerEvaluation.value u v (-branch t) = (ε : O) • y^5 := by
  let x := SeventeenKummerEvaluation.value u v (branch t)/SeventeenKummerEvaluation.value u v (-branch t)
  obtain ⟨J,hJ,_⟩ := descent_ideal t hu hd ju jv h
  change J^5=spanSingleton O⁰ x at hJ
  by_cases hz : J=0
  · have hx : x=0 := by simpa [hz] using hJ.symm
    exact ⟨1,0,by simpa [x] using hx⟩
  let I : FIˣ := Units.mk0 J hz
  have hI : (I : FI)^5=spanSingleton O⁰ x := hJ
  have hinv : onUnitIdeal exponent I = I⁻¹ :=
    Units.ext (root_anti_invariant (conjugate_ratio t ju jv) hI)
  let f (a : G) := ClassGroup.mk E (onUnitIdeal a I)
  have hf1 : f 1=ClassGroup.mk E I := by unfold f; rw [onUnitIdeal_one]
  apply (root_class hI).2.mp
  rw [←hf1]
  apply orbit_test f
  · intro a
    have pa : ((onUnitIdeal a I : FIˣ) : FI)^5 =
        spanSingleton O⁰ (IsFractionRing.ringEquivOfRingEquiv (K:=E) (L:=E) (sigmaO a) x) := by
      change ((onIdeal a) (I : FI))^5=_
      rw [← map_pow,hI]
      exact FractionalIdeal.ringEquivOfRingEquiv_spanSingleton ..
    exact (root_class pa).1
  · rw [hf1]
    exact hR I
  · intro a
    simp only [f,onUnitIdeal_mul,hinv,map_inv]
  · intro b
    simpa only [f,mul_comm b,onUnitIdeal_mul] using hS (onUnitIdeal b I)

end Proofs.Beal.SeventeenStickelberger
