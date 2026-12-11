module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integrating the two regular differentials on the quintic disk at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenDiskPrimitives

open PowerSeries Finset Filter
open scoped Polynomial Topology

variable {O : Type*} [CommRing O]

/-- The reciprocal branch at zero, in any ring in which two is invertible. -/
theorem reciprocal_branch (h2 : IsUnit (2:O)) :
    ∃ F : O⟦X⟧, constantCoeff F=1 ∧ F^2*(1+X)=1 ∧ 2*coeff 1 F= -1 := by
  let P : O⟦X⟧ := (1+X)^2-1
  have hp : constantCoeff P=0 := by simp [P]
  have hp' : IsUnit (coeff 1 P) := by simpa [P,coeff_one_pow] using h2
  let Q := P.substInvOfIsUnit hp'
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hp'
  have hX : substAlgHom (R:=O) hQ X=Q := by simpa only [coe_substAlgHom] using subst_X (R:=O) hQ
  have hsub : substAlgHom (R:=O) hQ P=X := by simpa only [coe_substAlgHom] using P.subst_substInvOfIsUnit_right hp hp'
  let S := 1+Q
  have hs0 : constantCoeff S=1 := by simp [S,Q,P.constantCoeff_substInvOfIsUnit hp']
  have hs2 : S^2=1+X := by
    have h : (1+Q)^2-1=X := by simpa [P,hX] using hsub
    dsimp [S]; linear_combination h
  let F := S.invOfUnit 1
  have hprod : S*F=1 := S.mul_invOfUnit 1 (by simpa using hs0)
  have hF : constantCoeff F=1 := by simpa [hs0] using congrArg constantCoeff hprod
  have he : F^2*(1+X)=1 := by rw [←hs2,←mul_pow,mul_comm F S,hprod,one_pow]
  have h := congrArg (coeff 1) he
  simp [coeff_one_mul,coeff_one_pow,hF] at h
  refine ⟨F,hF,he,?_⟩
  linear_combination h

/-- The polynomial in S(T)²=1+5H(T). The last coefficient satisfies
5h=x⁵+d for the translated model. -/
noncomputable def diskH (x h : O) : O[X] :=
  Polynomial.C x*Polynomial.X^2 + Polynomial.C (2*x^2)*Polynomial.X^4 +
  Polynomial.C (2*x^3)*Polynomial.X^6 + Polynomial.C (x^4)*Polynomial.X^8 +
  Polynomial.C h*Polynomial.X^10

theorem translated_square (x h d : O) (hh : 5*h=x^5+d) :
    (1+Polynomial.C x*Polynomial.X^2)^5+Polynomial.C d*Polynomial.X^10 =
      1+5*diskH x h := by
  unfold diskH
  have e := congrArg (Polynomial.C : O →+* O[X]) hh
  simp only [map_mul,map_add,map_pow,map_ofNat] at e
  simp only [map_mul,map_pow,map_ofNat]
  linear_combination -(Polynomial.X^10)*e

private theorem degree_bound (x h : O) : (diskH x h).natDegree≤10 := by
  unfold diskH; compute_degree

private theorem poly_coeff (x h : O) (n : ℕ) : (diskH x h).coeff n =
    (if 2=n then x else 0)+(if 4=n then 2*x^2 else 0)+(if 6=n then 2*x^3 else 0)+
      (if 8=n then x^4 else 0)+(if 10=n then h else 0) := by
  simp only [diskH,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

noncomputable abbrev diskInput (x h : O) : O⟦X⟧ := C 5 * (diskH x h : O⟦X⟧)
private theorem input_subst (x h : O) : HasSubst (diskInput x h) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,poly_coeff]
  simp

/-- Coefficient at degree j of an outer power; the inner polynomial has degree ten. -/
private theorem power_coeff (x h : O) (j n : ℕ) :
    coeff j ((diskInput x h)^n) = 5^n*((diskH x h)^n).coeff j := by
  rw [show (diskInput x h)^n = C (5^n) * (((diskH x h)^n : O[X]) : O⟦X⟧) by
    rw [diskInput,mul_pow,map_pow,Polynomial.coe_pow],coeff_C_mul,Polynomial.coeff_coe]

private def orderBound (j : ℕ) := (j+9)/10

private theorem coeff_divisibility (F : O⟦X⟧) (x h : O) (j : ℕ) :
    (5:O)^orderBound j ∣ coeff j (F.subst (diskInput x h)) := by
  classical
  rw [coeff_subst' (input_subst x h),finsum_eq_sum _ (coeff_subst_finite' (input_subst x h) F j)]
  apply Finset.dvd_sum
  intro n _
  rw [smul_eq_mul,power_coeff]
  by_cases hn : j≤10*n
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold orderBound; omega)) _) _
  · have hdeg : ((diskH x h)^n).natDegree<j :=
      (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left n (degree_bound x h)).trans_eq (Nat.mul_comm _ _))).trans_lt (by omega)
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]

private theorem jet (F : O⟦X⟧) (h0 : constantCoeff F=1) (x h : O) :
    ∃ E : O⟦X⟧, ∀ j, coeff j (F.subst (diskInput x h)) =
      coeff j 1 + (5*coeff 1 F)*(diskH x h).coeff j + 25*coeff j E := by
  have hd : X^2 ∣ F-(1+C (coeff 1 F)*X) := by
    rw [X_pow_dvd_iff]
    intro j hj
    interval_cases j <;> simp [coeff_zero_eq_constantCoeff_apply,h0]
  obtain ⟨U,hU⟩ := hd
  let φ := substAlgHom (R:=O) (input_subst x h)
  have hX : φ X=diskInput x h := substAlgHom_X (R:=O) (input_subst x h)
  have hC (v : O) : φ (C v)=C v := φ.commutes v
  have eqn : F=1+C (coeff 1 F)*X+X^2*U := by linear_combination hU
  have eqn' := congrArg φ eqn
  simp only [map_add,map_one,map_mul,map_pow,hC,hX] at eqn'
  let E := (diskH x h : O⟦X⟧)^2*φ U
  have H : F.subst (diskInput x h) = 1+C (5*coeff 1 F)*(diskH x h : O⟦X⟧)+C 25*E := by
    rw [← coe_substAlgHom (input_subst x h)]
    change φ F=_
    rw [eqn']
    dsimp only [diskInput,E]
    rw [map_mul,show C (25:O)=(C (5:O))^2 from by rw [← map_pow]; norm_num]
    ring
  exact ⟨E,fun j => by rw [H]; simp only [map_add,coeff_C_mul,Polynomial.coeff_coe]⟩

private theorem exponential_bound (n : ℕ) : 10*n+3 < 5^(n-n/2+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have h := ih (n+1) (by omega)
      rw [show n+3-(n+3)/2+1=(n+1-(n+1)/2+1)+1 by omega,pow_succ]
      omega

private theorem denominator_loss {j r : ℕ} (hr : r≤2) :
    (j+r+1).factorization 5 + orderBound j / 2 ≤ orderBound j := by
  let n := orderBound j
  have hd : 5^((j+r+1).factorization 5) ≤ j+r+1 :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (j+r+1) 5)
  have hj : j≤10*n := by dsimp [n,orderBound]; omega
  have hk : 5^((j+r+1).factorization 5) < 5^(n-n/2+1) :=
    (hd.trans (show j+r+1≤10*n+3 by omega)).trans_lt (exponential_bound n)
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<5)).mp hk
  change _+n/2≤n
  omega

/-- Integral coefficients of the primitive of Tʳ F(5H(T)). At degree
j+r+1 the coefficient retains at least floor(ceil(j/10)/2) factors of five. -/
theorem primitive_coefficients (units : ∀ k : ℕ, ¬5 ∣ k → IsUnit (k:O))
    (F : O⟦X⟧) (x h : O) {r : ℕ} (hr : r≤2) :
    ∃ b : ℕ → O, ∀ j, ((j+r+1 : ℕ):O)*b j=coeff j (F.subst (diskInput x h)) ∧
      (5:O)^((j+9)/10/2) ∣ b j := by
  classical
  apply Classical.axiomOfChoice (β:=fun _ : ℕ => O)
    (r:=fun j b => ((j+r+1 : ℕ):O)*b=coeff j (F.subst (diskInput x h)) ∧
      (5:O)^((j+9)/10/2) ∣ b)
  intro j
  let v := (j+r+1).factorization 5
  let k := ordCompl[5] (j+r+1)
  have hn : 5^v*k=j+r+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hcast : (5:O)^v*(k:O)=((j+r+1:ℕ):O) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun i : ℕ => (i:O)) hn
  obtain ⟨unit,hunit⟩ := units k (Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (by omega))
  obtain ⟨a,ha⟩ := coeff_divisibility F x h j
  have hv : v+orderBound j/2≤orderBound j := denominator_loss hr
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hv
  refine ⟨(↑unit⁻¹ : O)*(5^(orderBound j/2+e)*a),?_,?_⟩
  · rw [←hcast,←hunit,ha]
    conv_rhs => rw [he,add_assoc,pow_add]
    simp [mul_assoc]
  · exact ⟨(↑unit⁻¹ : O)*5^e*a,by change _=5^(orderBound j/2)*_; rw [pow_add]; ring⟩

/-- The normalized primitive series converges even when the parameter u is
a unit. Its tail bound is independent of u and of the depth m. -/
theorem converges [UniformSpace O] [IsUniformAddGroup O] [NonarchimedeanAddGroup O]
    [CompleteSpace O] (adic : ∀ U ∈ 𝓝 (0:O), ∃ k : ℕ, ∀ a : O, 5^k ∣ a → a ∈ U)
    (b : ℕ → O) (bd : ∀ j, (5:O)^((j+9)/10/2) ∣ b j)
    (m r : ℕ) (u : O) : Summable (fun j => b j * (5:O)^(m*(j+r)) *u^(j+r+1)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop,Filter.tendsto_def]
  intro U hU
  obtain ⟨k,hk⟩ := adic U hU
  apply Filter.eventually_atTop.2
  refine ⟨20*k,fun j hj => hk _ ?_⟩
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact (pow_dvd_pow (5:O) (show k≤(j+9)/10/2 by omega)).trans (bd j)

/-- These are coefficients of the formal primitive with constant zero. -/
theorem primitive_derivative (G : O⟦X⟧) (b : ℕ → O) (r : ℕ)
    (hb : ∀ j, ((j+r+1 : ℕ):O)*b j=coeff j G) :
    derivative (X^(r+1)*mk b)=X^r*G := by
  ext n
  rw [coeff_derivative,coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases hr : r≤n
  · simp only [hr,show r+1≤n+1 by omega,ite_true,coeff_mk]
    have H := hb (n-r)
    rw [show n-r+r+1=n+1 by omega,Nat.cast_add,Nat.cast_one] at H
    simpa only [show n+1-(r+1)=n-r by omega,mul_comm (b _)] using H
  · simp [hr,show ¬ r+1≤n+1 by omega]

private theorem reduced_coeff [IsDomain O] [CharZero O] {k : Type*} [Field k] [CharP k 5]
    (ρ : O →+* k) (F : O⟦X⟧) (h0 : constantCoeff F=1) (x h : O)
    {r : ℕ} (hr : r=0 ∨ r=2) (b : ℕ → O)
    (hb : ∀ j, ((j+r+1 : ℕ):O)*b j=coeff j (F.subst (diskInput x h)) ∧
      (5:O)^((j+9)/10/2) ∣ b j) (j : ℕ) :
    ρ (b j) = (if j=0 then ((r+1:ℕ):k)⁻¹ else 0) +
      (if j+r+1=5 then ρ (coeff 1 F)*ρ ((diskH x h).coeff j) else 0) := by
  have h5 : (5:k)=0 := CharP.cast_eq_zero k 5
  obtain ⟨E,hE⟩ := jet F h0 x h
  have eqn := (hb j).1.trans (hE j)
  have redEq : ((j+r+1:ℕ):k)*ρ (b j)=if j=0 then 1 else 0 := by
    have H := congrArg ρ eqn
    simp only [map_mul,map_add,map_natCast,map_ofNat,coeff_one,h5,zero_mul,add_zero,
      show (25:k)=0 by linear_combination (5:k)*h5] at H
    split_ifs at H ⊢ <;> simpa using H
  have ne (hd : ¬5 ∣ j+r+1) : ((j+r+1:ℕ):k)≠0 := fun hh => hd ((CharP.cast_eq_zero_iff k 5 _).mp hh)
  by_cases hj : j=0
  · subst j
    have hd : ¬5 ∣ 0+r+1 := by rcases hr with rfl|rfl <;> decide
    simp only [zero_add,ite_true,ite_eq_right (show r+1≠5 by omega),add_zero] at redEq ⊢
    exact (eq_inv_of_mul_eq_one_right redEq)
  rw [ite_eq_right hj,zero_add]
  rw [ite_eq_right hj] at redEq
  by_cases hd : 5 ∣ j+r+1
  · by_cases large : 11≤j
    · rw [ite_eq_right (show j+r+1≠5 by omega)]
      obtain ⟨v,hv⟩ := (pow_dvd_pow (5:O) (show 1≤(j+9)/10/2 by omega)).trans (hb j).2
      rw [hv,map_mul,map_pow,map_ofNat,h5,zero_pow (by decide : 1≠0),zero_mul]
    · obtain ⟨a,ha⟩ := hd
      have hh : (a:O)*b j=coeff 1 F*(diskH x h).coeff j+5*coeff j E := by
        apply mul_left_cancel₀ (by norm_num : (5:O)≠0)
        rw [ha,Nat.cast_mul,Nat.cast_ofNat,coeff_one,ite_eq_right hj,zero_add] at eqn
        linear_combination eqn
      have hred := congrArg ρ hh
      simp only [map_add,map_mul,map_natCast,map_ofNat,h5,zero_mul,add_zero] at hred
      by_cases e : a=1
      · subst a; simpa [ha] using hred
      · have e2 : a=2 := by omega
        subst a
        rw [ite_eq_right (show j+r+1≠5 by omega)]
        have hj' : j=7 ∨ j=9 := by omega
        have hz : (diskH x h).coeff j=0 := by rcases hj' with rfl|rfl <;> simp [poly_coeff]
        rw [hz,map_zero,mul_zero] at hred
        exact (mul_eq_zero.mp hred).resolve_left <| (fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff k 5 2).mp h))
  · rw [ite_eq_right (show j+r+1≠5 by rintro h; rw [h] at hd; exact hd (dvd_refl _))]
    exact (mul_eq_zero.mp redEq).resolve_left (ne hd)

/-- Integral coefficients with their formal antiderivative relation and a
uniform lower bound on their divisibility, including at unit parameters. -/
structure IntegratedDifferential (G : O⟦X⟧) (r : ℕ) where
  term : ℕ → O
  relation (j : ℕ) : ((j+r+1 : ℕ):O)*term j=coeff j G
  tail (j : ℕ) : (5:O)^((j+9)/10/2) ∣ term j

namespace IntegratedDifferential

variable {G : O⟦X⟧} {r : ℕ}

/-- Value divided by 5ᵐ at T=5ᵐu, defined without dividing in O. -/
noncomputable def value [TopologicalSpace O] (P : IntegratedDifferential G r) (m : ℕ) (u : O) : O :=
  ∑' j, P.term j*(5:O)^(m*(j+r))*u^(j+r+1)

theorem formal_derivative (P : IntegratedDifferential G r) :
    derivative ((X : O⟦X⟧)^(r+1)*PowerSeries.mk P.term)=X^r*G := primitive_derivative _ _ _ P.relation

theorem hasSum_value [UniformSpace O] [IsUniformAddGroup O] [NonarchimedeanAddGroup O]
    [CompleteSpace O] (adic : ∀ U ∈ 𝓝 (0:O), ∃ k : ℕ, ∀ a : O, 5^k ∣ a → a ∈ U)
    (P : IntegratedDifferential G r) (m : ℕ) (u : O) :
    HasSum (fun j => P.term j*(5:O)^(m*(j+r))*u^(j+r+1)) (P.value m u) :=
  (converges adic P.term P.tail m r u).hasSum

/-- The normalized value really multiplies back to the primitive at 5ᵐu. -/
theorem rescale_value [UniformSpace O] [IsUniformAddGroup O] [NonarchimedeanAddGroup O]
    [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
    (adic : ∀ U ∈ 𝓝 (0:O), ∃ k : ℕ, ∀ a : O, 5^k ∣ a → a ∈ U)
    (P : IntegratedDifferential G r) (m : ℕ) (u : O) :
    (5:O)^m*P.value m u=P.value 0 (5^m*u) := by
  have left := (P.hasSum_value adic m u).mul_left (5^m)
  apply left.unique
  convert P.hasSum_value adic 0 (5^m*u) using 1
  funext j
  simp only [zero_mul,pow_zero,mul_one,mul_pow,←pow_mul, Nat.mul_add,pow_add]
  ring

end IntegratedDifferential

private theorem reduce_value [IsDomain O] [CharZero O] [UniformSpace O] [IsUniformAddGroup O]
    [NonarchimedeanAddGroup O] [CompleteSpace O] {k : Type*} [Field k] [CharP k 5]
    [TopologicalSpace k] [T2Space k] (ρ : O →+* k) (hρ : Continuous ρ)
    (adic : ∀ U ∈ 𝓝 (0:O), ∃ n : ℕ, ∀ a : O, 5^n ∣ a → a ∈ U)
    (F : O⟦X⟧) (h0 : constantCoeff F=1) (x h : O) {r : ℕ} (hr : r=0 ∨ r=2)
    (P : IntegratedDifferential (F.subst (diskInput x h)) r) (m : ℕ) (u : O) :
    ρ (P.value m u) = ((r+1:ℕ):k)⁻¹*(5:k)^(m*r)*(ρ u)^(r+1) +
      ρ (coeff 1 F)*ρ ((diskH x h).coeff (4-r))*(5:k)^(m*4)*(ρ u)^5 := by
  classical
  let term := fun j => P.term j*(5:O)^(m*(j+r))*u^(j+r+1)
  have hc := reduced_coeff ρ F h0 x h hr P.term (fun j => ⟨P.relation j,P.tail j⟩)
  have hf : HasSum (fun j => ρ (term j)) (∑ j ∈ ({0,4-r} : Finset ℕ), ρ (term j)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hn : j≠0 ∧ j≠4-r := by simpa using hj
    simp [term,hc,hn.1,show j+r+1≠5 by omega]
  have hl := (P.hasSum_value adic m u).map ρ.toAddMonoidHom hρ
  have heq := hl.unique hf
  have hn : 0≠4-r := by omega
  simpa [term,hc,hn,Ne.symm hn,show 4-r+r=4 by omega,show r≠4 by omega,map_ofNat] using heq

/-- The two primitive values on the translated quintic, including unit
parameters. At positive depth the normalized residue direction is (0,u). -/
theorem disk_primitive_values [IsDomain O] [CharZero O] [UniformSpace O] [IsUniformAddGroup O]
    [NonarchimedeanAddGroup O] [CompleteSpace O] {k : Type*} [Field k] [CharP k 5]
    [TopologicalSpace k] [T2Space k] (ρ : O →+* k) (hρ : Continuous ρ)
    (units : ∀ n : ℕ, ¬5 ∣ n → IsUnit (n:O))
    (adic : ∀ U ∈ 𝓝 (0:O), ∃ n : ℕ, ∀ a : O, 5^n ∣ a → a ∈ U)
    (x h d : O) (hh : 5*h=x^5+d) :
    ∃ (S G : O⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C x*X^2)^5+C d*X^10 ∧
      ∀ (m : ℕ) (u : O),
        ρ (A.value m u) = (if m=0 then (ρ u)^3/3 - ρ x*(ρ u)^5/2 else 0) ∧
        ρ (L.value m u) = (if m=0 then ρ u-(ρ x)^2*(ρ u)^5 else ρ u) := by
  obtain ⟨F,h0,he,h1⟩ := reciprocal_branch (units 2 (by decide))
  let G := F.subst (diskInput x h)
  let φ := substAlgHom (R:=O) (input_subst x h)
  have hX : φ X=diskInput x h := substAlgHom_X (R:=O) _
  have hG : φ F=G := congrFun (coe_substAlgHom (R:=O) (input_subst x h)) F
  have hg : G^2*(1+diskInput x h)=1 := by
    simpa only [map_pow,map_mul,map_add,map_one,hX,hG] using congrArg φ he
  have hi : constantCoeff (diskInput x h)=0 := by
    rw [map_mul,constantCoeff_C,←coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,poly_coeff]; simp
  have hG0 : constantCoeff G=1 := by
    obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff (F-1)=0 by simp [h0])
    have H : F=1+X*U := by linear_combination hU
    rw [←hG,H,map_add,map_one,map_mul,hX,map_add,map_one,map_mul,hi,zero_mul,add_zero]
  obtain ⟨a,ha⟩ := primitive_coefficients units F x h (r:=2) (by decide)
  obtain ⟨b,hb⟩ := primitive_coefficients units F x h (r:=0) (by decide)
  let A : IntegratedDifferential G 2 := ⟨a,fun j => (ha j).1,fun j => (ha j).2⟩
  let L : IntegratedDifferential G 0 := ⟨b,fun j => (hb j).1,fun j => (hb j).2⟩
  let S := G*(1+diskInput x h)
  refine ⟨S,G,A,L,by simp [S,hG0,hi],by dsimp [S]; linear_combination hg,?_,?_⟩
  · have H := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=O)) (translated_square x h d hh)
    have H' : (1+C x*X^2)^5+C d*X^10=1+diskInput x h := by
      simpa only [map_pow,map_add,map_mul,map_one,map_ofNat,Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C,Polynomial.coe_X, diskInput, map_ofNat] using H
    rw [H']; dsimp only [S]; linear_combination (1+diskInput x h)*hg
  · intro m u
    have H := reduce_value ρ hρ adic F h0 x h (r:=2) (.inr rfl) A m u
    have J := reduce_value ρ hρ adic F h0 x h (r:=0) (.inl rfl) L m u
    have hlin : 2*ρ (coeff 1 F)= -1 := by simpa only [map_mul,map_ofNat,map_neg,map_one] using congrArg ρ h1
    have hn : (2:k)≠0 := fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff k 5 2).mp h)
    have hc : ρ (coeff 1 F)= -1/2 := (eq_div_iff hn).mpr (by linear_combination hlin)
    have h5 : (5:k)=0 := CharP.cast_eq_zero k 5
    rw [H,J]
    cases m with
    | zero => constructor <;> simp [poly_coeff,hc,map_ofNat] <;> field_simp [hn] <;> ring
    | succ m => simp [h5,poly_coeff]

end Proofs.Beal.SeventeenDiskPrimitives
