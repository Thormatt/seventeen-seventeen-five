module

public import Proofs.Beal.SeventeenReductionCharts
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # Interpolating an infinity-disk point and two distinct ordinary points -/

@[expose] public section
namespace Proofs.Beal.SeventeenGoodDiskAddition

section Algebra
variable {O : Type*} [CommRing O]

def quad (b c x : O) := x^2+b*x+c
def line (v₁ v₀ x : O) := v₁*x+v₀
def cubic (w₂ w₁ w₀ x : O) := x^3+w₂*x^2+w₁*x+w₀

/-- After substituting x=s⁻², these are the reversed U,V,W. -/
theorem reversed_root (s A S U V W : O) (hu : IsUnit U)
    (curve : S^2=U*W+s^6*V^2) (slope : A*U=S-s^3*V) : W-2*s^3*A*V-A^2*U=0 := by
  apply hu.mul_left_cancel
  rw [mul_zero]
  calc
    _ = U*W+s^6*V^2-(A*U+s^3*V)^2 := by ring
    _ = 0 := by rw [slope,sub_add_cancel,←curve]; ring

def nextConst (s A c v₀ w₀ : O) := A^2*c+2*s*A*v₀-s^2*w₀
def nextLinear (s A b v₁ w₁ c' : O) := s^2*c'+A^2*b+2*s*A*v₁-s^2*w₁

/-- The monic residual quadratic after the known infinity root is removed.
All its coefficients are obtained by ring operations, even at s=0. -/
theorem residual_factor (s A b c v₁ v₀ w₂ w₁ w₀ x : O)
    (rev : (1+w₂*s^2+w₁*s^4+w₀*s^6) -
      2*s^3*A*(v₁+s^2*v₀)-A^2*(1+b*s^2+c*s^4)=0) :
    let c' := nextConst s A c v₀ w₀
    let b' := nextLinear s A b v₁ w₁ c'
    s^2*cubic w₂ w₁ w₀ x-2*s*A*line v₁ v₀ x-A^2*quad b c x =
      (s^2*x-1)*quad b' c' x := by
  dsimp [nextConst,nextLinear,cubic,line,quad]
  linear_combination x^2*rev

/-- The conjugate residual ordinate has a regular expression with value V
at s=0. The square identity gives the actual curve equation. -/
theorem residual_ordinate (s : O) (A : Oˣ) (U V W f : O)
    (curve : f=U*W+V^2) (root : s^2*W-2*s*(A:O)*V-(A:O)^2*U=0) :
    let y := V-s*W*(↑A⁻¹:O)
    (s*y= -(s*V+(A:O)*U)) ∧ y^2=f := by
  dsimp only
  constructor
  · apply A.isUnit.mul_left_cancel
    have inv := A.mul_inv
    linear_combination -root + (s^2*W)*congrArg (fun x : O => 1-x) inv
  · apply (A.isUnit.pow 2).mul_left_cancel
    rw [curve]
    have reg : (A:O)*(V-s*W*(↑A⁻¹:O))=(A:O)*V-s*W := by
      calc
        _ = (A:O)*V-s*W*((A:O)*(↑A⁻¹:O)) := by ring
        _ = _ := by rw [A.mul_inv,mul_one]
    rw [←mul_pow,reg]
    linear_combination W*root

end Algebra

section Branches
open PowerSeries
variable {O : Type*} [CommRing O]

private theorem quadratic_branch (b c : O⟦X⟧) (q : O)
    (hq : quad (constantCoeff b) (constantCoeff c) q=0)
    (simple : IsUnit (2*q+constantCoeff b)) :
    ∃ r : O⟦X⟧, constantCoeff r=q ∧ quad b c r=0 := by
  let J : Ideal O⟦X⟧ := Ideal.span {X}
  let p : Polynomial O⟦X⟧ := Polynomial.X^2+(Polynomial.C b*Polynomial.X+Polynomial.C c)
  have mon : p.Monic := Polynomial.monic_X_pow_add (by compute_degree; norm_num)
  have e : p.eval (C q) ∈ J := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    simpa [p,quad,add_assoc] using hq
  have unit : IsUnit (p.derivative.eval (C q)) := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [p,Polynomial.derivative_X_pow,one_add_one_eq_two,map_ofNat] using simple
  obtain ⟨r,root,hr⟩ := HenselianRing.is_henselian p mon (C q) e (unit.map (Ideal.Quotient.mk J))
  rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at hr
  exact ⟨r,hr,by simpa [p,Polynomial.IsRoot.def,quad,add_assoc] using root⟩

/-- A single formal signed slope with constant 1 produces a residual root
in each original ordinary disk. Their abscissae remain separated by a unit. -/
theorem ordinary_branches (A : O⟦X⟧) (a₀ : constantCoeff A=1)
    (q₁ q₂ v₁ v₀ w₁ w₀ : O) (separated : IsUnit (q₁-q₂)) :
    let c' := nextConst X A (C (q₁*q₂)) (C v₀) (C w₀)
    let b' := nextLinear X A (C (-(q₁+q₂))) (C v₁) (C w₁) c'
    ∃ r₁ r₂ : O⟦X⟧, constantCoeff r₁=q₁ ∧ constantCoeff r₂=q₂ ∧
      quad b' c' r₁=0 ∧ quad b' c' r₂=0 ∧ IsUnit (r₁-r₂) := by
  intro c' b'
  have hc : constantCoeff c'=q₁*q₂ := by simp [c',nextConst,a₀]
  have hb : constantCoeff b'= -(q₁+q₂) := by simp [b',nextLinear,a₀]
  obtain ⟨r₁,h₁,p₁⟩ := quadratic_branch b' c' q₁ (by rw [hb,hc]; unfold quad; ring)
    (by rw [hb,show 2*q₁+ -(q₁+q₂)=q₁-q₂ by ring]; exact separated)
  obtain ⟨r₂,h₂,p₂⟩ := quadratic_branch b' c' q₂ (by rw [hb,hc]; unfold quad; ring)
    (by rw [hb,show 2*q₂+ -(q₁+q₂)= -(q₁-q₂) by ring]; exact separated.neg)
  exact ⟨r₁,r₂,h₁,h₂,p₁,p₂,isUnit_iff_constantCoeff.mpr (by rwa [map_sub,h₁,h₂])⟩

end Branches

/-- The two traces needed when differentiating the three moving cubic roots. -/
theorem cubic_traces {K : Type*} [Field K] (x y z : K) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    let dx := (x-y)*(x-z)
    let dy := (y-x)*(y-z)
    let dz := (z-x)*(z-y)
    1/dx+1/dy+1/dz=0 ∧ x/dx+y/dy+z/dz=0 := by
  dsimp only
  have hyx := sub_ne_zero.mpr xy.symm
  have hzx := sub_ne_zero.mpr xz.symm
  have hzy := sub_ne_zero.mpr yz.symm
  constructor <;> field_simp [sub_ne_zero.mpr xy,sub_ne_zero.mpr xz,sub_ne_zero.mpr yz,hyx,hzx,hzy] <;> ring

end Proofs.Beal.SeventeenGoodDiskAddition
