module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # The nontrivial character product and the principal regulator cofactor -/

@[expose] public section
namespace Proofs.Beal.SeventeenRegulatorCofactor

open Matrix Finset
open scoped Classical
noncomputable section

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Inverting columns of the group determinant gives this difference convention. -/
def convolution (f : H → ℂ) : Matrix H H ℂ := Matrix.of fun a b => f (b-a)

def characterSum (f : H → ℂ) (χ : AddChar H ℂ) := ∑ a, f a * χ a

private theorem equal_cofactors (f : H → ℂ) (i : H) :
    (convolution f).adjugate i i = (convolution f).adjugate 0 0 := by
  let e := Equiv.addRight i
  have same : (convolution f).submatrix e e = convolution f := by
    ext a b
    simp [e,convolution]
  have h := congrArg (fun (M : Matrix H H ℂ) => M 0 0)
    ((Matrix.adjugate_submatrix_equiv_self e (convolution f)).symm.trans (congrArg Matrix.adjugate same))
  simpa [e] using h

omit [AddCommGroup H] in
private theorem trace_conjugate {P A D : Matrix H H ℂ} (detP : P.det ≠ 0)
    (h : A*P = P*D) : A.adjugate.trace = D.adjugate.trace := by
  have eq := congrArg Matrix.adjugate h
  simp only [Matrix.adjugate_mul_distrib] at eq
  apply mul_left_cancel₀ detP
  calc
    P.det * A.adjugate.trace = (P * P.adjugate * A.adjugate).trace := by
      rw [Matrix.mul_adjugate,smul_mul_assoc,one_mul,Matrix.trace_smul,smul_eq_mul]
    _ = (P.adjugate * A.adjugate * P).trace :=
      (Matrix.trace_mul_cycle P.adjugate A.adjugate P).symm
    _ = (D.adjugate * (P.adjugate*P)).trace := by rw [eq,Matrix.mul_assoc]
    _ = P.det * D.adjugate.trace := by
      rw [Matrix.adjugate_mul,mul_smul_comm,mul_one,Matrix.trace_smul,smul_eq_mul]

/-- For mean-zero data the product of the nontrivial Fourier eigenvalues is
the order of the group times a principal cofactor. Other eigenvalues may also vanish. -/
theorem character_product (f : H → ℂ) (zero : ∑ a, f a = 0) :
    (Fintype.card H : ℂ) * (convolution f).adjugate 0 0 =
      ∏ χ ∈ univ.erase (0 : AddChar H ℂ), characterSum f χ := by
  let e : H ≃ AddChar H ℂ := Fintype.equivOfCardEq AddChar.card_eq.symm
  let P : Matrix H H ℂ := Matrix.of fun a i => e i a
  let w := fun i => characterSum f (e i)
  have detP : P.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_col_iff.mp
      ((AddChar.linearIndependent H ℂ).comp e e.injective))
  have eigen : convolution f * P = P * Matrix.diagonal w := by
    ext a i
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    change (∑ b, f (b-a) * e i b) = e i a * ∑ k, f k * e i k
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro k
    simp only [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul]
    ring
  have tr := trace_conjugate detP eigen
  have left : (convolution f).adjugate.trace = (Fintype.card H : ℂ) * (convolution f).adjugate 0 0 := by
    simp [Matrix.trace,Matrix.diag,equal_cofactors]
  have wz : w (e.symm 0) = 0 := by simp [w,characterSum,zero]
  rw [←left,tr,Matrix.adjugate_diagonal,Matrix.trace_diagonal]
  rw [Finset.sum_eq_single (e.symm 0)]
  · refine Finset.prod_equiv (f := w) (g := characterSum f) e ?_ (fun _ _ => rfl)
    intro i
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact not_congr e.eq_symm_apply
  · intro i _ ne
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩) wz
  · simp

abbrev RealExponents := Additive ((ZMod 85)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 85)ˣ))

local instance realAddCommGroup : AddCommGroup RealExponents := Additive.addCommGroup
local instance realFintype : Fintype RealExponents := Fintype.ofFinite _

theorem real_exponents_card : Fintype.card RealExponents = 32 := by
  let S := Subgroup.zpowers (-1 : (ZMod 85)ˣ)
  have sc : Nat.card S = 2 := (Nat.card_zpowers _).trans
    (orderOf_eq_prime (by decide) (by decide))
  have gc : Nat.card (ZMod 85)ˣ = 64 := by rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
  have mul := S.card_mul_index
  rw [sc,gc,Subgroup.index_eq_card] at mul
  have size : Nat.card ((ZMod 85)ˣ ⧸ S) = 32 := by omega
  rw [←Nat.card_eq_fintype_card]
  exact size

/-- The group indexing the complex places at conductor 85 gives the factor 32. -/
theorem conductor_cofactor (f : RealExponents → ℂ) (zero : ∑ a, f a = 0) :
    32 * (convolution f).adjugate 0 0 =
      ∏ χ ∈ univ.erase (0 : AddChar RealExponents ℂ), characterSum f χ := by
  simpa only [real_exponents_card,Nat.cast_ofNat] using character_product f zero

/-- Delete the first row and column in any ordering of the 32 real exponent
classes. The determinant of the resulting 31 by 31 matrix is the cofactor. -/
theorem conductor_minor (f : RealExponents → ℂ) (zero : ∑ a, f a = 0)
    (e : Fin 32 ≃ RealExponents) :
    32 * ((convolution f).submatrix (fun i : Fin 31 => e i.succ) (fun i : Fin 31 => e i.succ)).det =
      ∏ χ ∈ univ.erase (0 : AddChar RealExponents ℂ), characterSum f χ := by
  let M := (convolution f).submatrix e e
  have h : M.adjugate 0 0 = (convolution f).adjugate 0 0 := by
    rw [show M.adjugate = (convolution f).adjugate.submatrix e e from
      Matrix.adjugate_submatrix_equiv_self e _]
    exact equal_cofactors f (e 0)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  simpa only [Fin.val_zero,Nat.zero_add,pow_zero,one_mul,Fin.succAbove_zero,M,Matrix.submatrix_submatrix,Function.comp_def] using
    ((congrArg (fun v : ℂ => 32*v) h).trans (conductor_cofactor f zero))

end
end Proofs.Beal.SeventeenRegulatorCofactor
