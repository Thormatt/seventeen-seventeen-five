module

public import Proofs.Beal.SeventeenMovingChart
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! # Transport of both differentials over the integral series ring -/

@[expose] public section
namespace Proofs.Beal.SeventeenIntegralTrace

open PowerSeries SeventeenMovingChart SeventeenReductionCharts
noncomputable section

/-- Extend a derivation to the fraction field by localizing its map to dual
numbers. The second component is the desired derivative. -/
theorem extend_derivation {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (D : Derivation R A A) (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    ∃ E : Derivation ℤ K K, ∀ a, E (algebraMap A K a)=algebraMap A K (D a) := by
  let i := algebraMap A K
  let jet : A →+* TrivSqZeroExt K K := {
    toFun := fun a => ⟨i a,i (D a)⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' a b := by
      apply TrivSqZeroExt.ext
      · exact map_add i a b
      · change i (D (a+b))=i (D a)+i (D b)
        rw [map_add,map_add]
    map_mul' a b := by
      apply TrivSqZeroExt.ext
      · exact map_mul i a b
      · change i (D (a*b))=i a*i (D b)+i (D a)*i b
        simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
        ring }
  have inv (s : nonZeroDivisors A) : IsUnit (jet s) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (i s)
    exact (IsLocalization.map_units K s)
  let j : K →+* TrivSqZeroExt K K := IsLocalization.lift inv
  have base (a : A) : j (i a)=jet a := IsLocalization.lift_eq inv a
  let fst := (TrivSqZeroExt.fstHom ℤ K K).toRingHom
  have id : fst.comp j=RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    change (j (i a)).fst=i a
    rw [base]; rfl
  have first (x : K) : (j x).fst=x := RingHom.congr_fun id x
  let d := ((TrivSqZeroExt.sndHom K K).toAddMonoidHom.comp j.toAddMonoidHom).toIntLinearMap
  let E : Derivation ℤ K K := Derivation.mk' d (by
    intro x y
    change (j (x*y)).snd=x • (j y).snd+y • (j x).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,op_smul_eq_smul,first,first])
  refine ⟨E,fun a => ?_⟩
  change (j (i a)).snd=i (D a)
  rw [base]; rfl

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

/-- The two velocities on a disk have integral coefficients, since the
ordinate is a unit and the branch is away from 2-torsion. -/
structure Speeds {π : O⟦X⟧} (P : Pair π) where
  a : O⟦X⟧
  b : O⟦X⟧
  left : (2*P.y₁)*a=derivative P.x₁
  right : (2*P.y₂)*b=derivative P.x₂

omit [IsDomain O] [CharZero O] in
theorem speeds_exist {π : O⟦X⟧} (P : Pair π)
    (u₁ : IsUnit (2*constantCoeff P.y₁)) (u₂ : IsUnit (2*constantCoeff P.y₂)) :
    Nonempty (Speeds P) := by
  have div (x y : O⟦X⟧) (h : IsUnit (2*constantCoeff y)) : ∃ a, (2*y)*a=derivative x := by
    have unit : IsUnit (2*y) := isUnit_iff_constantCoeff.mpr (by simpa only [map_mul,map_ofNat] using h)
    refine ⟨(↑unit.unit⁻¹:O⟦X⟧)*derivative x,?_⟩
    rw [←mul_assoc,show (2*y)*(↑unit.unit⁻¹:O⟦X⟧)=1 from unit.unit.mul_inv,one_mul]
  obtain ⟨a,ha⟩ := div _ _ u₁
  obtain ⟨b,hb⟩ := div _ _ u₂
  exact ⟨⟨a,b,ha,hb⟩⟩

/-- Both transported differential identities, inside the original integral
ring O[[T]]. The infinity ordinate and its reciprocal are actual series. -/
theorem integral_transport {p : O} {s S B : O⟦X⟧} {P Q : Pair (C p)}
    (T : Step P Q s S) (cent : SameCenter P Q) (hz : constantCoeff s=0)
    (ss : constantCoeff S=1) (on : S^2=quintic 1 (C p) 1 (s^2)) (nz : s≠0)
    (u₁ : IsUnit (2*constantCoeff P.y₁)) (u₂ : IsUnit (2*constantCoeff P.y₂))
    (inv : S*B=1) (U : Speeds P) (V : Speeds Q) :
    V.a+V.b=U.a+U.b-s^2*derivative s*B ∧
    Q.x₁*V.a+Q.x₂*V.b=P.x₁*U.a+P.x₂*U.b-derivative s*B := by
  let A := O⟦X⟧
  let K := FractionRing A
  let i := algebraMap A K
  have inj : Function.Injective i := IsFractionRing.injective A K
  obtain ⟨E,he⟩ := extend_derivation (A:=A) (R:=O) PowerSeries.derivative K
  let : Differential K := ⟨E⟩
  let : CharZero K := charZero_of_inj_zero fun n e => by
    have z : i (n:A)=i 0 := by rwa [map_natCast,map_zero]
    have a := congrArg (PowerSeries.constantCoeff (R:=O)) (inj z)
    simp only [map_natCast,map_zero] at a
    exact_mod_cast a
  have diff (a : O⟦X⟧) : Differential.deriv (i a)=i (derivative a) := he a
  have fixed : Differential.deriv (i (C p))=0 := by rw [diff,derivative_C,map_zero]
  have ns : i s≠0 := fun e => nz (inj (e.trans (map_zero i).symm))
  obtain ⟨h₀,h₁⟩ := T.transport cent hz ss on u₁ u₂ i ns fixed
  have velocity {x y v : O⟦X⟧} (hy : IsUnit (2*constantCoeff y)) (h : (2*y)*v=derivative x) :
      Differential.deriv (i x)/(2*i y)=i v := by
    have n : 2*i y≠0 := by
      have unit : IsUnit (2*y) := isUnit_iff_constantCoeff.mpr (by simpa only [map_mul,map_ofNat] using hy)
      simpa only [map_mul,map_ofNat] using (unit.map i).ne_zero
    apply (div_eq_iff n).mpr
    rw [diff,←h,map_mul,map_mul,map_ofNat]
    ring
  have is : (i S)⁻¹=i B := by
    have e := congrArg i inv
    simp only [map_mul,map_one] at e
    exact inv_eq_of_mul_eq_one_right e
  simp only [velocity u₁ U.left,velocity u₂ U.right,velocity (cent.y₁ ▸ u₁) V.left,
    velocity (cent.y₂ ▸ u₂) V.right] at h₀ h₁
  simp only [diff s,div_eq_mul_inv,is] at h₀ h₁
  exact ⟨inj (by simpa only [map_add,map_sub,map_mul,map_pow] using h₀),
    inj (by simpa only [map_add,map_sub,map_mul] using h₁)⟩

end
end Proofs.Beal.SeventeenIntegralTrace
