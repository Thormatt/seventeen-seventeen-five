module

public import Proofs.Beal.SeventeenDivision
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Exact interpolation from a local logarithm matrix at five

Compactness makes the logarithm image closed under 5-adic scalar
multiplication. A correction by five times a local point therefore preserves
every character of exponent five. -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalInterpolation

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "R" => ℤ_[5]
local notation "red" => (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A nonsingular residue matrix lifts the prescribed residue coefficients
to an exact interpolation, keeping the corrections divisible by five. -/
theorem matrix_correction (A : Matrix I I R) (target : I → R) (weights : I → ℕ)
    (det : (A.map red).det ≠ 0)
    (residue : ∀ i, red (target i) = red (A.mulVec (fun j => (weights j : R)) i)) :
    ∃ b : I → R, target = A.mulVec (fun j => (weights j : R)) + (5 : ℕ) • A.mulVec b := by
  classical
  have hdet : IsUnit A.det := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    simpa only [RingHom.map_det,RingHom.mapMatrix_apply] using det
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr hdet)
  let f := A.mulVec (fun j => (weights j : R))
  have hd (i : I) : (5:R) ∣ target i-f i := by
    have hm : target i-f i ∈ IsLocalRing.maximalIdeal R := by
      rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact residue i
    simpa only [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,Nat.cast_ofNat] using hm
  choose u hu using hd
  obtain ⟨b,hb⟩ := surj u
  refine ⟨b,?_⟩
  funext i
  rw [hb]
  change target i=f i+5 • u i
  rw [nsmul_eq_mul]
  linear_combination hu i

variable {L W V : Type*} [AddCommGroup L] [AddCommGroup W] [AddCommGroup V]
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace W] [T2Space W]
  [Module R W] [ContinuousSMul R W]

private theorem scalar_in_image (logarithm : L →+ W) (cont : Continuous logarithm)
    (s : R) (P : L) : s • logarithm P ∈ logarithm.range := by
  have closed : IsClosed (logarithm.range : Set W) := (isCompact_range cont).isClosed
  refine (PadicInt.denseRange_natCast (p:=5)).induction_on
    (p:=fun z : R => z • logarithm P ∈ logarithm.range) s ?_ ?_
  · exact closed.preimage (continuous_id.smul continuous_const)
  · intro n
    exact ⟨n • P, by simp [Nat.cast_smul_eq_nsmul]⟩

omit [DecidableEq I] [TopologicalSpace W] [T2Space W] [ContinuousSMul R W] in
private theorem chart_sum (chart : (I → R) →ₗ[R] W) (A : Matrix I I R) (b : I → R) :
    chart (A.mulVec b) = ∑ j, b j • chart (fun i => A i j) := by
  have eqn : A.mulVec b = ∑ j, b j • fun i => A i j := by
    ext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [eqn,map_sum]
  simp only [map_smul]

/-- Construct a point with the exact requested logarithm and the same
character as the given finite sum of samples. The chart need not span the
whole logarithm image. Continuity of the character is unnecessary. -/
theorem exact_sample (logarithm : L →+ W) (cont : Continuous logarithm)
    (character : L →+ V) (exponent : ∀ v : V, (5 : ℕ) • v = 0)
    (chart : (I → R) →ₗ[R] W) (A : Matrix I I R) (samples : I → L)
    (columns : ∀ j, logarithm (samples j)=chart (fun i => A i j))
    (target : I → R) (weights : I → ℕ) (det : (A.map red).det ≠ 0)
    (residue : ∀ i, red (target i) = red (A.mulVec (fun j => (weights j : R)) i)) :
    ∃ Q : L, logarithm Q=chart target ∧ character Q=∑ j, weights j • character (samples j) := by
  obtain ⟨b,hb⟩ := matrix_correction A target weights det residue
  have hin : chart (A.mulVec b) ∈ logarithm.range := by
    rw [chart_sum]
    apply logarithm.range.sum_mem
    intro j _
    rw [← columns]
    exact scalar_in_image logarithm cont _ _
  obtain ⟨S,hS⟩ := hin
  refine ⟨(∑ j, weights j • samples j)+5 • S,?_,?_⟩
  · rw [map_add,map_sum,map_nsmul,hS,hb,map_add,map_nsmul,chart_sum]
    simp [map_nsmul,columns,chart_sum,Nat.cast_smul_eq_nsmul]
  · simp [map_nsmul,exponent]

private theorem order_prime_to_five {H : Type*} [AddCommGroup H]
    (inject : Function.Injective (fun x : H => (5 : ℕ) • x)) {x : H}
    (finite : IsOfFinAddOrder x) : Nat.Coprime 5 (addOrderOf x) := by
  apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
  rintro ⟨k,hk⟩
  have hz := addOrderOf_nsmul_eq_zero x
  rw [hk,mul_smul] at hz
  have hx : k • x=0 := inject (by simpa using hz)
  have pos := finite.addOrderOf_pos
  have hkpos : 0<k := by omega
  have bound := Nat.le_of_dvd hkpos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  omega

omit [TopologicalSpace L] [CompactSpace L] [TopologicalSpace W] [T2Space W]
  [Module R W] [ContinuousSMul R W] in
/-- If the logarithm kernel is torsion and multiplication by five is
injective, a divided logarithm with a specified character gives an exact
group-theoretic root with that character. -/
theorem exact_root (logarithm : L →+ W) (character : L →+ V)
    (exponent : ∀ v : V, (5 : ℕ) • v = 0)
    (inject : Function.Injective (fun x : L => (5 : ℕ) • x))
    (kernel : ∀ x, logarithm x=0 → IsOfFinAddOrder x)
    (P Q : L) (m : ℕ) (division : logarithm P=(5^m : ℕ) • logarithm Q) :
    ∃ T : L, (5^m : ℕ) • T=P ∧ character T=character Q := by
  have ht := kernel (P-(5^m : ℕ) • Q) (by rw [map_sub,map_nsmul,division,sub_self])
  exact SeventeenDivision.correct_torsion character exponent (order_prime_to_five inject ht)
    (addOrderOf_nsmul_eq_zero _)

/-- The fixed character of any specified local fifth-power root of a global
point vanishes under the global descent and anti-invariance hypotheses. -/
theorem global_root_class {G H S A : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup S] [AddCommGroup A] (D : SeventeenDivision.DescentSquare G H S A)
    (u : H →+ H) (preserves : ∀ x ∈ Set.range D.loc, u x ∈ Set.range D.loc)
    (four : ∀ x : H, u (5 • x)=D.localStep^[4] x)
    (h : A →+ A) (anti : ∀ p : G, h (D.restrict (D.globalClass p))= -D.restrict (D.globalClass p))
    (exponent : ∀ v : A, (5 : ℕ) • v=0) {m : ℕ} {Q : H}
    (global : (5^m : ℕ) • Q ∈ Set.range D.loc) (fixed : h (D.localClass Q)=D.localClass Q) :
    D.localClass Q=0 :=
  SeventeenDivision.fixed_class_vanishes D h anti
    (SeventeenDivision.lift_five_power D u preserves four m Q global) fixed (exponent _)

/-- A global point in a residue direction forces the normalized sample
character in that direction to vanish. A nonzero measured character excludes
the point, including every nonzero prime-field multiple of its direction. -/
theorem global_sample_test {G H S : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup S]
    (D : SeventeenDivision.DescentSquare G H S V)
    (u : H →+ H) (preserves : ∀ x ∈ Set.range D.loc, u x ∈ Set.range D.loc)
    (four : ∀ x : H, u (5 • x)=D.localStep^[4] x)
    (involution : V →+ V)
    (anti : ∀ p : G, involution (D.restrict (D.globalClass p))= -D.restrict (D.globalClass p))
    (base : L →+ H) (embedding : Function.Injective base)
    (fixed : ∀ x : L, involution (D.localClass (base x))=D.localClass (base x))
    (exponent : ∀ v : V, (5 : ℕ) • v=0)
    (logarithm : L →+ W) (cont : Continuous logarithm)
    (kernel : ∀ x, logarithm x=0 → IsOfFinAddOrder x)
    (chart : (I → R) →ₗ[R] W) (A : Matrix I I R) (samples : I → L)
    (columns : ∀ j, logarithm (samples j)=chart (fun i => A i j))
    (det : (A.map red).det ≠ 0)
    (P : L) (global : base P ∈ Set.range D.loc) (m : ℕ) (target : I → R)
    (division : logarithm P=(5^m : ℕ) • chart target)
    (scale : ℕ) (unit_scale : Nat.Coprime scale 5) (weights : I → ℕ)
    (residue : ∀ i, red (target i) =
      red (A.mulVec (fun j => ((scale*weights j : ℕ) : R)) i)) :
    ∑ j, weights j • D.localClass (base (samples j)) = 0 := by
  let c := D.localClass.comp base
  have inject : Function.Injective (fun x : L => (5 : ℕ) • x) := by
    intro x y hxy
    apply embedding
    apply D.unique_local.iterate 4
    rw [←four,←four,←map_nsmul,←map_nsmul]
    exact congrArg (fun z => u (base z)) hxy
  obtain ⟨Q,hQ,hc⟩ := exact_sample logarithm cont c exponent chart A samples columns
    target (fun j => scale*weights j) det residue
  obtain ⟨T,hT,hc'⟩ := exact_root logarithm c exponent inject kernel P Q m (hQ ▸ division)
  have gl : (5^m : ℕ) • base T ∈ Set.range D.loc := by rwa [←map_nsmul,hT]
  have hz : c T=0 := global_root_class D u preserves four involution anti exponent gl (fixed T)
  let v := ∑ j, weights j • D.localClass (base (samples j))
  have hs : scale • v=0 := calc
    _ = ∑ j, (scale*weights j) • c (samples j) := by simp [v,c,Finset.smul_sum,mul_smul]
    _ = c T := hc.symm.trans hc'.symm
    _ = 0 := hz
  obtain ⟨b,hb⟩ := SeventeenDivision.coprime_torsion_multiple unit_scale (exponent v)
  change v=0
  rw [← hb,smul_comm,hs,smul_zero]

end Proofs.Beal.SeventeenLocalInterpolation
