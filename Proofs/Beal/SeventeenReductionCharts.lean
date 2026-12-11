module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Good reduction charts for the exponent-17 local quintics at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenReductionCharts

open IsLocalRing

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {O : Type*} [CommRing O]

/-- The homogenized quintic for the chart at finite U. -/
def quintic (a π c b : O) : O :=
  c^5 + a*π^3*c^4*b + 2*a*π^2*c^3*b^2 + 2*a*π*c^2*b^3 + a*c*b^4

/-- With z=1/U, w=V/U³, the other chart has w²=reverseQuintic a π z. -/
def reverseQuintic (a π z : O) : O :=
  z + a*π^3*z^2 + 2*a*π^2*z^3 + 2*a*π*z^4 + a*z^5

theorem quintic_change (a π θ μ : O) (ha : a*π^4=5) (hμ : μ^2=θ*π) (c v : O) :
    quintic a π c (μ^2*v) = (c+θ*v)^5-(θ*v)^5 := by
  rw [hμ]
  unfold quintic
  linear_combination (θ*v*c^4+2*θ^2*v^2*c^3+2*θ^3*v^3*c^2+θ^4*v^4*c)*ha

theorem affine_change (a π θ μ d : O) (ha : a*π^4=5) (hμ : μ^2=θ*π) (hθ : θ^5 = -d)
    (U : O) :
    (θ+μ^2*U)^5+d=μ^10*quintic a π U 1 := by
  have hc := quintic_change a π θ μ ha hμ (μ^2*U) 1
  unfold quintic at hc ⊢
  linear_combination -hc + hθ

theorem chart_gluing (a π U z V w : O) (hi : U*z=1) (hw : w=V*z^3)
    (hV : V^2=quintic a π U 1) : w^2=reverseQuintic a π z := by
  rw [hw,mul_pow,hV]
  unfold quintic reverseQuintic
  calc
    _ = z*(U*z)^5+a*π^3*z^2*(U*z)^4+2*a*π^2*z^3*(U*z)^3+
      2*a*π*z^4*(U*z)^2+a*z^5*(U*z) := by ring
    _ = _ := by rw [hi]; ring

/-- Recover the disk parameter from a point, using the even square root s at
b=1/(X-x). These identities give the inverse on the punctured disk. -/
theorem disk_inverse {K : Type*} [Field K] (X Y x d s : K) (hX : X-x ≠ 0)
    (hY : Y ≠ 0) (curve : Y^2=X^5+d)
    (branch : s^2=(1+x/(X-x))^5+d/(X-x)^5) :
    let t := (X-x)^2*s/Y
    t^2=(X-x)⁻¹ ∧ t≠0 ∧ x+t⁻¹^2=X ∧ Y*t^5=s := by
  let t := (X-x)^2*s/Y
  have h1 : 1 + x/(X-x)=X/(X-x) := by field_simp; ring
  have h2 : s^2=Y^2/(X-x)^5 := by rw [branch,h1,div_pow,←add_div,curve]
  have ht : t^2=(X-x)⁻¹ := by
    dsimp [t]
    rw [div_pow,mul_pow,h2]
    field_simp
  have ht0 : t≠0 := fun h => by
    have h' := ht
    rw [h,zero_pow (by decide : 2≠0)] at h'
    exact (inv_ne_zero hX) h'.symm
  refine ⟨ht,ht0,?_,?_⟩
  · change x+t⁻¹^2=X
    rw [inv_pow,ht,inv_inv]; ring
  · change Y*t^5=s
    calc
      _ = Y*(t^2)^2*t := by ring
      _ = _ := by rw [ht]; dsimp [t]; field_simp

variable [IsLocalRing O]

omit [IsLocalRing O] in
/-- Translating a nontrivial fifth root of unity gives the required
cyclotomic equation on its difference from one. -/
theorem translated_cyclotomic [IsDomain O] (ξ : O) (hξ : ξ^5=1) (hn : ξ≠1) :
    (ξ-1)^4+5*(ξ-1)^3+10*(ξ-1)^2+10*(ξ-1)+5=0 := by
  have h : (ξ-1)*((ξ-1)^4+5*(ξ-1)^3+10*(ξ-1)^2+10*(ξ-1)+5)=0 := by
    linear_combination hξ
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

/-- The translated fifth cyclotomic equation gives the integral coefficient
5/π⁴ along with its residue, without dividing by a nonunit. -/
theorem cyclotomic_scale [CharP (ResidueField O) 5] (π : O) (hπ : π^4+5*π^3+10*π^2+10*π+5=0) :
    residue O π=0 ∧ ∃ a : O, a*π^4=5 ∧ residue O a = -1 := by
  let D := π^3+2*π^2+2*π+1
  have hf : (5:ResidueField O)=0 := CharP.cast_eq_zero _ 5
  have ht : (10:ResidueField O)=0 := by linear_combination 2*hf
  have hp := congrArg (residue O) hπ
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,hf,ht,zero_mul,add_zero] at hp
  have h0 : residue O π=0 := eq_zero_of_pow_eq_zero hp
  have hd : residue O D=1 := by simp [D,h0]
  obtain ⟨e,he⟩ := (residue_ne_zero_iff_isUnit D).mp (hd ▸ one_ne_zero)
  have hi : D*(↑e⁻¹:O)=1 := by rw [←he]; exact e.mul_inv
  have ht' : π^4 = -5*D := by dsimp [D]; linear_combination hπ
  refine ⟨h0,-(↑e⁻¹:O),?_,?_⟩
  · rw [ht']; linear_combination 5*hi
  · have h := congrArg (residue O) hi
    simp only [map_mul,map_one,hd,one_mul] at h
    rw [map_neg,h]

/-- In characteristic five these are the equations on the special fiber. -/
theorem special_charts (a π : O) (hp : residue O π=0) (ha : residue O a = -1) (u z : O) :
    residue O (quintic a π u 1)=(residue O u)^5-residue O u ∧
    residue O (reverseQuintic a π z)=residue O z-(residue O z)^5 := by
  simp [quintic,reverseQuintic,hp,ha,sub_eq_add_neg]

/-- The two reduced equations have a unit partial derivative everywhere. -/
theorem special_derivatives {k : Type*} [Field k] [CharP k 5] :
    Polynomial.derivative ((Polynomial.X : Polynomial k)^5-Polynomial.X) = -1 ∧
    Polynomial.derivative ((Polynomial.X : Polynomial k)-(Polynomial.X)^5) = 1 := by
  have h : Polynomial.derivative ((Polynomial.X : Polynomial k)^5) = 0 := by
    rw [Polynomial.derivative_X_pow,CharP.cast_eq_zero k 5,map_zero,zero_mul]
  simp only [map_sub,h,Polynomial.derivative_X,zero_sub,sub_zero,and_self]

private theorem mu_reduces (π θ μ : O) (hp : residue O π=0) (hμ : μ^2=θ*π) :
    residue O μ=0 := by
  apply eq_zero_of_pow_eq_zero (n:=2)
  simp only [←map_pow,hμ,map_mul,hp,mul_zero]

/-- A unit c gives the two integral coordinates in the infinity chart.
The equations with c uniquely fix both coordinates in the integer ring. -/
private theorem point_in_chart (a π θ μ c t s : O) (ha : a*π^4=5) (hμ : μ^2=θ*π)
    (hp : residue O π=0) (hc : IsUnit c) (hs : s^2=(c+θ*t^2)^5-(θ*t^2)^5) :
    ∃ z w : O, c*z=μ^2*t^2 ∧ c^3*w=μ*t*s ∧
      w^2=reverseQuintic a π z ∧ residue O z=0 ∧ residue O w=0 := by
  obtain ⟨e,he⟩ := hc
  let i : O := ↑e⁻¹
  have hi : c*i=1 := by rw [←he]; exact e.mul_inv
  have hm := mu_reduces π θ μ hp hμ
  refine ⟨μ^2*t^2*i,μ*t*s*i^3,?_,?_,?_,by simp [hm],by simp [hm]⟩
  · calc _ = μ^2*t^2*(c*i) := by ring
         _ = _ := by rw [hi,mul_one]
  · calc _ = μ*t*s*(c*i)^3 := by ring
         _ = _ := by rw [hi,one_pow,mul_one]
  · rw [←quintic_change a π θ μ ha hμ c (t^2)] at hs
    calc
      _ = μ^2*t^2*i^6*s^2 := by ring
      _ = _ := by
        rw [hs]
        unfold reverseQuintic quintic
        calc
          _ = (μ^2*t^2*i)*(c*i)^5+a*π^3*(μ^2*t^2*i)^2*(c*i)^4+
            2*a*π^2*(μ^2*t^2*i)^3*(c*i)^3+2*a*π*(μ^2*t^2*i)^4*(c*i)^2+
            a*(μ^2*t^2*i)^5*(c*i) := by ring
          _ = _ := by rw [hi]; ring

/-- Every integral parameter in the sample disk maps to the point at infinity
of the same special fiber, including t=0 and every unit t. -/
theorem sample_specializes [CharP (ResidueField O) 5] (a π θ μ d x t s : O) (ha : a*π^4=5) (hμ : μ^2=θ*π)
    (hp : residue O π=0) (hθ : θ^5 = -d) (hx : (residue O x)^5 = -residue O d)
    (hs : s^2=(1+x*t^2)^5+d*t^10) :
    let c := 1+(x-θ)*t^2
    ∃ z w : O, c*z=μ^2*t^2 ∧ c^3*w=μ*t*s ∧
      w^2=reverseQuintic a π z ∧ residue O z=0 ∧ residue O w=0 := by
  dsimp only
  have hθ' : (residue O θ)^5 = -residue O d := by rw [←map_pow,hθ,map_neg]
  have hh : residue O x-residue O θ=0 := by
    apply eq_zero_of_pow_eq_zero (n:=5); rw [sub_pow_char,hx,hθ',sub_self]
  apply point_in_chart a π θ μ _ t s ha hμ hp
  · apply (residue_ne_zero_iff_isUnit _).mp
    simp [map_sub,hh]
  · rw [hs]
    linear_combination t^10*hθ

/-- Every original affine point with unit ordinate, including either sign
of the even endpoint and all points in its residue disk, has the same reduction. -/
theorem endpoint_specializes (a π θ μ d X Y : O) (ha : a*π^4=5) (hμ : μ^2=θ*π)
    (hp : residue O π=0) (hθ : θ^5 = -d) (hy : residue O Y ≠ 0) (h : Y^2=X^5+d) :
    ∃ z w : O, (X-θ)*z=μ^2 ∧ (X-θ)^3*w=μ*Y ∧
      w^2=reverseQuintic a π z ∧ residue O z=0 ∧ residue O w=0 := by
  have hu : IsUnit (X-θ) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro hz
    have hh := sub_eq_zero.mp (show residue O X-residue O θ=0 by simpa using hz)
    have hh' : (residue O Y)^2=0 := by
      rw [←map_pow,h,map_add,map_pow,hh,←map_pow,hθ,map_neg,neg_add_cancel]
    exact hy (eq_zero_of_pow_eq_zero hh')
  have hs : Y^2=(X-θ+θ*1^2)^5-(θ*1^2)^5 := by rw [h]; linear_combination hθ
  simpa only [one_pow,mul_one] using point_in_chart a π θ μ (X-θ) 1 Y ha hμ hp hu hs

end Proofs.Beal.SeventeenReductionCharts
