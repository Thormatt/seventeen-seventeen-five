module

public import Proofs.Beal.SeventeenDiskPrimitives
public import Proofs.Beal.SeventeenFiveCompletion
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Integrated differentials in the octic completion at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenOcticPrimitives

open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenDiskPrimitives
open PowerSeries Filter
open scoped Topology PowerSeries

noncomputable def maximalIdeal : Ideal R := Ideal.span {(5:R)}

noncomputable scoped instance completionIdeal : WithIdeal R := ⟨maximalIdeal⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable local instance : Field (κ five) := Ideal.Quotient.field five
noncomputable scoped instance residueIdeal : WithIdeal (κ five) := ⟨⊥⟩

private theorem ideal_map : five.map (ι five)=maximalIdeal := by
  calc
    _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
    _ = _ := by rw [Set.image_singleton,map_ofNat]; rfl

private instance : IsAdicComplete maximalIdeal R := by
  rw [←ideal_map]
  exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing

private instance : CompleteSpace R :=
  ((IsAdic.isAdicComplete_iff (I:=maximalIdeal) rfl).mp inferInstance).1

private instance : T2Space R :=
  ((IsAdic.isAdicComplete_iff (I:=maximalIdeal) rfl).mp inferInstance).2

private instance : T2Space (κ five) :=
  (IsAdic.isHausdorff_iff (I:=(⊥:Ideal (κ five))) rfl).mp inferInstance

private theorem residue_continuous : Continuous residue := by
  apply (WithIdeal.uniformContinuous_of_map_le (f:=residue) ?_).continuous
  change (Ideal.span {(5:R)}).map residue ≤ ⊥
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have h5 : (5:κ five)=0 := CharP.cast_eq_zero (κ five) 5
  simp [h5]

private instance : Nontrivial R := (AdicCompletion.evalOneₐ_surjective five).nontrivial

private instance : CharZero R := by
  apply charZero_of_injective_algebraMap (R:=Integers)
  intro x y h
  apply smul_left_injective Integers (one_ne_zero : (1:R)≠0)
  simpa [Algebra.smul_def] using h

private theorem factor {x : R} (hx : x ≠ 0) :
    ∃ (m : ℕ) (v : R), x=5^m*v ∧ residue v≠0 := by
  have fin : FiniteMultiplicity (5:R) x := by
    by_contra hn
    apply hx
    apply IsHausdorff.haus' (I:=maximalIdeal)
    intro n
    rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,maximalIdeal,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact FiniteMultiplicity.not_iff_forall.mp hn n
  obtain ⟨v,hv,hunit⟩ := fin.exists_eq_pow_mul_and_not_dvd
  exact ⟨_,v,hv,fun e => hunit ((residue_zero_iff _).mp e)⟩

private instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y he
    by_contra! both
    obtain ⟨i,a,ha,ha0⟩ := factor both.1
    obtain ⟨j,b,hb,hb0⟩ := factor both.2
    have H : ((5:Integers)^(i+j)) • (a*b) = 0 := by
      rw [Algebra.smul_def,map_pow,map_ofNat,pow_add]
      rw [ha,hb] at he
      linear_combination he
    have hv := (smul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))
    exact (mul_ne_zero ha0 hb0) (by rw [←map_mul,hv,map_zero])

private instance : IsDomain R := NoZeroDivisors.to_isDomain _

private theorem nat_units (n : ℕ) (hn : ¬5∣n) : IsUnit (n:R) := by
  let I := RingHom.ker residue
  let : IsAdicComplete I R := by
    change IsAdicComplete (RingHom.ker (red five)) R
    rw [AdicCompletion.ker_evalOneₐ_eq_map five five.fg_of_isNoetherianRing,ideal_map]
    infer_instance
  let : IsLocalHom (Ideal.Quotient.mk I) :=
    isLocalHom_of_le_jacobson (HenselianRing.jac (R:=R) (I:=I))
  apply isUnit_of_map_unit (Ideal.Quotient.mk I)
  rw [←RingHom.quotientKerEquivOfSurjective_symm_apply (AdicCompletion.evalOneₐ_surjective five)]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  rw [map_natCast]
  exact mt (CharP.cast_eq_zero_iff (κ five) 5 n).mp hn

private theorem adic_basis (U : Set R) (hU : U∈𝓝 (0:R)) :
    ∃ n : ℕ, ∀ a : R, 5^n ∣ a → a∈U := by
  obtain ⟨n,_,hn⟩ := maximalIdeal.hasBasis_nhds_zero_adic.mem_iff.mp hU
  exact ⟨n,fun a ha => hn (by simpa [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha)⟩

/-- Both series converge for all integral parameters of the actual completion.
Their normalized values are given uniformly at every depth. -/
theorem primitive_values :
    ∃ (S G : R⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      ∀ (m : ℕ) (v : R),
        residue (A.value m v) = (if m=0 then (residue v)^3/3-residue origin*(residue v)^5/2 else 0) ∧
        residue (L.value m v) = (if m=0 then residue v-(residue origin)^2*(residue v)^5 else residue v) := by
  obtain ⟨h,hh⟩ := origin_congruence
  exact disk_primitive_values residue residue_continuous nat_units adic_basis origin h (curveConstant five) hh.symm

/-- At a point forced by the integer equation the two integrals, divided by
the exact power of five, reduce to the nonzero direction (0,n/(2a)).
The same pair of integrals gives the unit-depth sample formulas. -/
theorem solution_and_samples {a b c : ℤ} (nonzero : a*b*c ≠ 0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) :
    ∃ (S G : R⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      (∀ T : R, residue (A.value 0 T)=(residue T)^3/3-residue origin*(residue T)^5/2 ∧
        residue (L.value 0 T)=residue T-(residue origin)^2*(residue T)^5) ∧
      ∃ (u n : ℤ) (m : ℕ) (w : Integers) (v : SignedParameter five origin a b u w),
        a+b=17^4*u^5 ∧ 0<m ∧ u=5^m*n ∧ ¬(5:ℤ) ∣ n ∧
        let T := (u:R)*(v.unit:R)
        let V := (n:R)*(v.unit:R)
        let s := ZMod.castHom (dvd_refl 5) (κ five) (tangentScalar a n)
        T=5^m*V ∧ ordinate T=16*((a:R)-b)*(v.unit:R)^5 ∧
        (5:R)^m*A.value m V=A.value 0 T ∧ (5:R)^m*L.value m V=L.value 0 T ∧
        residue (A.value m V)=0 ∧ residue (L.value m V)=s ∧ s≠0 := by
  obtain ⟨S,G,A,L,h0,hinv,hsq,values⟩ := primitive_values
  refine ⟨S,G,A,L,h0,hinv,hsq,fun T => by simpa using values 0 T,?_⟩
  obtain ⟨u,n,m,w,hs,hm,hn,hn5,hnz,hw,existsV⟩ := of_solution nonzero prim eqn h17 odd
  have hf : (5:Integers) ∈ five := Ideal.subset_span (by simp)
  obtain ⟨v⟩ := existsV five hf origin
  obtain ⟨hT,hV⟩ := normalized_residue five m hn v
  refine ⟨u,n,m,w,v,hs,hm,hn,hn5,hT,integer_point_ordinate v hs hw,?_,?_,?_,?_,?_⟩
  · rw [hT]; exact A.rescale_value adic_basis m _
  · rw [hT]; exact L.rescale_value adic_basis m _
  · simpa [Nat.ne_of_gt hm] using (values m ((n:R)*(v.unit:R))).1
  · apply Eq.trans _ hV
    have hv := (values m ((n:R)*(v.unit:R))).2
    split at hv
    · omega
    · exact hv
  · exact (map_ne_zero (ZMod.castHom (dvd_refl 5) (κ five))).mpr hnz

end Proofs.Beal.SeventeenOcticPrimitives
