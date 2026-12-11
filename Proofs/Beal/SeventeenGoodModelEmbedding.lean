module

public import Proofs.Beal.SeventeenDiskEvaluation
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # The octic integral disk in the completed algebraic closure at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenGoodModelEmbedding

open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticPrimitives
open SeventeenTraceField SeventeenDiskEvaluation SeventeenAbelDiskPullback SeventeenDiskPrimitives
open Filter PowerSeries
open scoped Topology NNReal

noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev V := 𝓞_ℂ_[5]
private abbrev J : Ideal V := Ideal.span {(5:V)}

private theorem valuation_norm (x : ℂ_[5]) : (Valued.v x : ℝ≥0) = ‖x‖₊ := by
  apply NNReal.eq
  rw [coe_nnNorm,PadicComplex.norm_eq_norm,Valuation.norm_def]
  change _ = ((MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x) : ℝ≥0) : ℝ)
  rw [Valuation.embedding_restrict]

private theorem mem_integers (x : ℂ_[5]) : x∈V ↔ ‖x‖≤1 := by
  change (Valued.v x : ℝ≥0) ≤ 1 ↔ _
  rw [valuation_norm]
  rfl

private theorem five_norm : ‖(5:ℂ_[5])‖=(5:ℝ)⁻¹ := by
  rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 5,norm_algebraMap']
  exact Padic.norm_p (p:=5)

private theorem precision (x : V) (n : ℕ) : x∈J^n ↔ ‖(x:ℂ_[5])‖≤‖(5:ℂ_[5])‖^n := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    change ‖(5:ℂ_[5])^n*(y:ℂ_[5])‖ ≤ _
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((mem_integers _).mp y.property)
  · intro h
    have hn : 0<‖(5:ℂ_[5])‖^n := by rw [five_norm]; positivity
    let y := (x:ℂ_[5]) / (5:ℂ_[5])^n
    have hy : y ∈ V := (mem_integers _).mpr (by
      rw [show ‖y‖=‖(x:ℂ_[5])‖/‖(5:ℂ_[5])‖^n by simp [y]]
      exact (div_le_one hn).mpr h)
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    change (x:ℂ_[5]) = (5:ℂ_[5])^n*y
    dsimp [y]
    field_simp

private theorem powers_are_balls (n : ℕ) :
    ((J^n : Ideal V) : Set V) = ((↑) : V → ℂ_[5]) ⁻¹' Metric.closedBall 0 (‖(5:ℂ_[5])‖^n) := by
  ext x
  exact (precision x n).trans (by simp [Metric.mem_closedBall])

private theorem adic : IsAdic J := by
  apply isAdic_iff.mpr
  constructor
  · intro n
    rw [powers_are_balls]
    apply IsOpen.preimage continuous_subtype_val
    exact IsUltrametricDist.isOpen_closedBall _ (by rw [five_norm]; positivity)
  · intro s hs
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show ‖(5:ℂ_[5])‖<1 by rw [five_norm]; norm_num)
    exact ⟨n,fun x hx => hsub (by
      change dist (x:ℂ_[5]) 0 < ε
      rw [dist_zero_right]
      exact ((precision x n).mp hx).trans_lt hn)⟩

private instance : CompleteSpace V := by
  apply IsComplete.completeSpace_coe
  apply IsClosed.isComplete
  change IsClosed {x : ℂ_[5] | x∈V}
  simp only [mem_integers]
  exact isClosed_le continuous_norm continuous_const

private instance : IsAdicComplete J V := adic.isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩

private def globalEmbedding : K →ₐ[ℚ] ℂ_[5] := IsAlgClosed.lift

private def integerMap : Integers →+* V :=
  (globalEmbedding.toRingHom.comp (algebraMap Integers K)).codRestrict V.toSubring (by
    intro x
    have hi : IsIntegral ℤ (globalEmbedding (x:K)) := x.property.map (globalEmbedding.restrictScalars ℤ)
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff (R:=V) (K:=ℂ_[5]) |>.mp hi.tower_top
    exact ha ▸ a.property)

private def level (n : ℕ) : Integers ⧸ five^n →+* V ⧸ J^n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (J^n)).comp integerMap) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [five,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simpa only [map_ofNat,map_pow] using map_dvd integerMap hx)

private def residueMap (n : ℕ) : R →+* V ⧸ J^n := (level n).comp (AdicCompletion.evalₐ five n).toRingHom

private theorem compatible {m n : ℕ} (hmn : m≤n) :
    (Ideal.Quotient.factorPow J hmn).comp (residueMap n) = residueMap m := by
  ext x
  obtain ⟨c,rfl⟩ := AdicCompletion.mk_surjective five Integers x
  simp only [residueMap,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
    AdicCompletion.evalₐ_mk,level,Ideal.Quotient.lift_mk,Ideal.Quotient.factorPow,Ideal.Quotient.factor_mk]
  have close := AdicCompletion.AdicCauchySequence.mk_eq_mk hmn c
  rw [smul_eq_mul,Ideal.mul_top] at close
  exact congrArg (level m) close

private def lift : R →+* V := IsAdicComplete.liftRingHom J residueMap compatible

/-- The octic completion mapped into the actual complete 5-adic field. -/
@[no_expose] def embedding : R →+* ℂ_[5] := (PadicComplexInt 5).toSubring.subtype.comp lift

theorem bounded (x : R) : ‖embedding x‖≤1 := (mem_integers _).mp (lift x).property

theorem embedding_continuous : Continuous embedding := by
  apply continuous_of_continuousAt_zero embedding
  rw [ContinuousAt, map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show ‖(5:ℂ_[5])‖<1 by rw [five_norm]; norm_num)
  apply (maximalIdeal.hasBasis_nhds_zero_adic.mem_iff.mpr ⟨n,trivial,?_⟩)
  intro x hx
  change x∈maximalIdeal^n at hx
  rw [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hx
  obtain ⟨y,rfl⟩ := hx
  change dist (embedding (5^n*y)) 0 < ε
  rw [dist_zero_right,map_mul,map_pow,map_ofNat,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (bounded y)).trans_lt hn

private theorem map_five : five.map (ι five)=maximalIdeal := by
  calc
    _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
    _ = _ := by rw [Set.image_singleton,map_ofNat]; rfl

private instance : IsAdicComplete maximalIdeal R := by
  rw [←map_five]
  exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing

private instance : maximalIdeal.IsMaximal := by
  rw [←map_five]
  exact AdicCompletion.isMaximal_map_of_le five five le_rfl five.fg_of_isNoetherianRing

private instance : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal maximalIdeal

theorem embedding_injective : Function.Injective embedding := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra nonzero
  have fin : FiniteMultiplicity (5:R) x := by
    by_contra hn
    apply nonzero
    apply IsHausdorff.haus' (I:=maximalIdeal)
    intro n
    rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,maximalIdeal,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact FiniteMultiplicity.not_iff_forall.mp hn n
  obtain ⟨v,hv,hu⟩ := fin.exists_eq_pow_mul_and_not_dvd
  have unit : IsUnit v := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.eq_maximalIdeal (inferInstance : maximalIdeal.IsMaximal),
      maximalIdeal,Ideal.mem_span_singleton]
    exact hu
  rw [hv,map_mul,map_pow,map_ofNat] at hx
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (unit.map embedding).ne_zero hx

private theorem unit_of_nonzero_reduction {x : R} (h : residue x≠0) : IsUnit x := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [←IsLocalRing.eq_maximalIdeal (inferInstance : maximalIdeal.IsMaximal),
    maximalIdeal,Ideal.mem_span_singleton,←residue_zero_iff]
  exact h

private theorem constant_unit : IsUnit (curveConstant five) := by
  let k := κ five
  let : Field k := Ideal.Quotient.field five
  let t := (Ideal.Quotient.mk five) SeventeenTraceField.integralTrace
  have root : SeventeenUnitSieve.traceRelation t=0 := by
    simpa [t,SeventeenUnitSieve.traceRelation,map_ofNat] using congrArg (Ideal.Quotient.mk five) trace_is_root
  have ht : (2:k)+t ≠ 0 := by
    intro e
    have tv : t= -2 := by linear_combination e
    rw [tv] at root
    norm_num [SeventeenUnitSieve.traceRelation] at root
  have h2 : (2:k)≠0 := fun e => (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff k 5 2).mp e)
  have h17 : (17:k)≠0 := fun e => (by decide : ¬5∣17) ((CharP.cast_eq_zero_iff k 5 17).mp e)
  apply unit_of_nonzero_reduction
  intro bad
  have e := congrArg residue (constant_eq five)
  simp only [map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat,bad,mul_zero] at e
  have ne := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 8 h17)) ht)
  exact ne e.symm

private theorem unit_norm (u : Rˣ) : ‖embedding (u:R)‖=1 := by
  apply le_antisymm (bounded _)
  calc
    (1:ℝ) = ‖embedding ((u:R)*(↑u⁻¹:R))‖ := by simp
    _ = ‖embedding (u:R)‖*‖embedding (↑u⁻¹:R)‖ := by rw [map_mul,norm_mul]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (bounded _)

private theorem small_center {θ : ℂ_[5]} (hθ : θ^5= -embedding (curveConstant five)) (ht : ‖θ‖≤1) :
    ‖embedding origin-θ‖<1 := by
  let w : V := ⟨θ,(mem_integers _).mpr ht⟩
  let o := lift origin
  have hw : w^5= -lift (curveConstant five) := Subtype.ext hθ
  obtain ⟨q,hq⟩ := origin_congruence
  have eq := congrArg lift hq
  simp only [map_add,map_pow,map_mul,map_ofNat] at eq
  have div : (o-w)^5∈J^1 := by
    rw [pow_one,Ideal.mem_span_singleton]
    refine ⟨lift q-o*w*(o-w)*(o^2-o*w+w^2),?_⟩
    dsimp [o]
    linear_combination eq - hw
  have h := (precision _ 1).mp div
  change ‖(embedding origin-θ)^5‖≤_ at h
  rw [norm_pow,pow_one,five_norm] at h
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 5≠0)).mp (h.trans_lt (by norm_num))

/-- Fix one choice of model constants, valid simultaneously on the whole original disk. -/
theorem parameters :
    ∃ π θ μ : ℂ_[5], π^4=5 ∧ θ^5= -embedding (curveConstant five) ∧ μ^2=θ*π ∧
      ‖π‖<1 ∧ ‖θ‖=1 ∧ μ≠0 ∧ ‖μ‖<1 ∧ ‖embedding origin-θ‖<1 := by
  obtain ⟨π,hπ⟩ := IsAlgClosed.exists_pow_nat_eq (5:ℂ_[5]) (by decide : 0<4)
  obtain ⟨θ,hθ⟩ := IsAlgClosed.exists_pow_nat_eq (-embedding (curveConstant five)) (by decide : 0<5)
  obtain ⟨μ,hμ⟩ := IsAlgClosed.exists_pow_nat_eq (θ*π) (by decide : 0<2)
  have dn : ‖embedding (curveConstant five)‖=1 := by simpa only [constant_unit.unit_spec] using unit_norm constant_unit.unit
  have tn := congrArg norm hθ
  rw [norm_pow,norm_neg,dn] at tn
  have t1 : ‖θ‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 5≠0)).mp tn
  have pn := congrArg norm hπ
  rw [norm_pow,five_norm] at pn
  have p1 : ‖π‖<1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 4≠0)).mp (pn ▸ by norm_num)
  have mn := congrArg norm hμ
  rw [norm_pow,norm_mul,t1,one_mul] at mn
  have m1 := (pow_lt_one_iff_of_nonneg (norm_nonneg μ) (by decide : 2≠0)).mp (mn.trans_lt p1)
  have nz : μ≠0 := by
    intro e
    rw [e,norm_zero,zero_pow (by decide),eq_comm,norm_eq_zero] at mn
    rw [mn] at hπ
    norm_num at hπ
  exact ⟨π,θ,μ,hπ,hθ,hμ,p1,t1,nz,m1,small_center hθ t1.le⟩

/-- The convergence statement in a fixed coefficient field for the entire octic disk. -/
def DiskIntegrals {L : Type*} [NormedField L] [CharZero L]
    (i : R →+* L) (π θ μ : L) : Prop :=
    ∀ (S G : R⟦X⟧) (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0),
      constantCoeff S=1 → S*G=1 → S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 →
      ∀ v : R,
        let g := chartParameter μ (i origin-θ)
        let s := seriesValue g (i v)
        let B := goodReciprocal 1 π
        HasSum (fun n => coeff n g*(i v)^n) s ∧ ‖s‖<1 ∧
        HasSum (fun n => coeff n (integral (X^2*B))*s^n) (μ^3*i (D.value 0 v)) ∧
        HasSum (fun n => coeff n (integral B)*s^n)
          (μ*(i (I.value 0 v)+(i origin-θ)*i (D.value 0 v)))

private theorem integrals_of_parameters {L : Type*} [NormedField L] [CharZero L]
    [IsUltrametricDist L] [NormedAlgebra ℚ_[5] L] [CompleteSpace L]
    (i : R →+* L) (ci : Continuous i) (bound : ∀ v, ‖i v‖≤1)
    (π θ μ : L) (hπ : π^4=5) (hθ : θ^5= -i (curveConstant five)) (hμ : μ^2=θ*π)
    (p1 : ‖π‖<1) (m1 : ‖μ‖<1) (hd : ‖i origin-θ‖<1) : DiskIntegrals i π θ μ := by
  intro S G D I s0 inv sq v
  exact octic_good_integrals i ci 1 π θ μ (by rwa [one_mul])
    hμ hθ (by simp) p1.le m1 hd S G s0 inv sq D I v (bound v)

/-- Both normalized good integrals in the actual complete field, with one
choice of signed model for every octic parameter and both differentials. -/
theorem disk_integrals :
    ∃ π θ μ : ℂ_[5], π^4=5 ∧ θ^5= -embedding (curveConstant five) ∧ μ^2=θ*π ∧ μ≠0 ∧
      DiskIntegrals embedding π θ μ := by
  obtain ⟨π,θ,μ,hπ,hθ,hμ,p1,_,nz,m1,hd⟩ := parameters
  exact ⟨π,θ,μ,hπ,hθ,hμ,nz,
    integrals_of_parameters embedding embedding_continuous bounded π θ μ hπ hθ hμ p1 m1 hd⟩

end
end Proofs.Beal.SeventeenGoodModelEmbedding
