module

public import Proofs.Beal.SeventeenEvenIteratedDescent
public import Proofs.Beal.SeventeenOcticDiskTorsion
import all Proofs.Beal.SeventeenGoodModelEmbedding
import all Proofs.Beal.SeventeenDiskEvaluation
import all Proofs.Beal.SeventeenDiskHensel
import all Proofs.Beal.SeventeenSignedGoodPoint
import Mathlib.Tactic

/-! # Signed good-model coordinates for the two even-curve disk primitives -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenGoodDisk
open PowerSeries SeventeenEvenDiskDifference SeventeenEvenEndpoint SeventeenEvenSampleCharacter
open SeventeenDiskEvaluation SeventeenAbelDiskPullback SeventeenGoodModelEmbedding
open SeventeenOcticPrimitives SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenDiskPrimitives
open SeventeenReductionCharts SeventeenSignedGoodPoint
noncomputable section
attribute [local instance] SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs

theorem even_unit : IsUnit evenConstant := by
  apply residue_unit
  intro h
  have rc := center_fifth
  rw [h,neg_zero] at rc
  have z := eq_zero_of_pow_eq_zero rc
  have e := SeventeenEvenSamples.center_character
  rw [z,zero_pow (by decide)] at e
  exact (neg_ne_zero.mpr one_ne_zero) e.symm

private theorem center_near {θ : ℂ_[5]} (root : θ^5= -embedding evenConstant) (ht : ‖θ‖≤1) :
    ‖embedding center-θ‖<1 := by
  let w : V := ⟨θ,(mem_integers _).mpr ht⟩
  let o := lift center
  have hw : w^5= -lift evenConstant := Subtype.ext root
  obtain ⟨q,hq⟩ := (residue_zero_iff (center^5+evenConstant)).mp (by
    rw [map_add,map_pow,center_fifth,neg_add_cancel])
  have eq := congrArg lift hq
  simp only [map_add,map_pow,map_mul,map_ofNat] at eq
  have div : (o-w)^5∈J^1 := by
    rw [pow_one,Ideal.mem_span_singleton]
    refine ⟨lift q-o*w*(o-w)*(o^2-o*w+w^2),?_⟩
    dsimp [o]
    linear_combination eq-hw
  have h := (precision _ 1).mp div
  change ‖(embedding center-θ)^5‖≤_ at h
  rw [norm_pow,pow_one,five_norm] at h
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 5≠0)).mp (h.trans_lt (by norm_num))

theorem parameters : ∃ π θ μ : ℂ_[5], π^4=5 ∧ θ^5= -embedding evenConstant ∧ μ^2=θ*π ∧
    ‖π‖<1 ∧ ‖θ‖=1 ∧ μ≠0 ∧ ‖μ‖<1 ∧ ‖embedding center-θ‖<1 := by
  obtain ⟨π,_,_,hp,_,_,p1,_⟩ := SeventeenGoodModelEmbedding.parameters
  obtain ⟨θ,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-embedding evenConstant) (by decide : 0<5)
  obtain ⟨μ,hm⟩ := IsAlgClosed.exists_pow_nat_eq (θ*π) (by decide : 0<2)
  have dn : ‖embedding evenConstant‖=1 := by simpa only [even_unit.unit_spec] using unit_norm even_unit.unit
  have tn := congrArg norm ht
  rw [norm_pow,norm_neg,dn] at tn
  have t1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 5≠0)).mp tn
  have mn := congrArg norm hm
  rw [norm_pow,norm_mul,t1,one_mul] at mn
  have m1 := (pow_lt_one_iff_of_nonneg (norm_nonneg μ) (by decide : 2≠0)).mp (mn.trans_lt p1)
  have nz : μ≠0 := by
    intro e
    rw [e,norm_zero,zero_pow (by decide),eq_comm,norm_eq_zero] at mn
    rw [mn] at hp
    norm_num at hp
  exact ⟨π,θ,μ,hp,ht,hm,p1,t1,nz,m1,center_near ht t1.le⟩

section
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[5] K] [CompleteSpace K]

/-- Numerical equality of both primitives in the good chart, including the
unit boundary of the original octic parameter. -/
theorem readings_at (i : R →+* K) (ci : Continuous i) (ib : ∀ t, ‖i t‖≤1)
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i evenConstant) (hm : μ^2=θ*π)
    (pp : ‖π‖≤1) (mn : ‖μ‖<1) (cn : ‖i center-θ‖<1) (P : Primitives) (v : R) :
    let g := chartParameter μ (i center-θ)
    let s := seriesValue g (i v)
    let B := goodReciprocal 1 π
    HasSum (fun n => coeff n g*i v^n) s ∧ ‖s‖<1 ∧
    HasSum (fun n => coeff n (integral (X^2*B))*s^n) (μ^3*i (P.D.value 0 v)) ∧
    HasSum (fun n => coeff n (integral B)*s^n) (μ*(i (P.I.value 0 v)+(i center-θ)*i (P.D.value 0 v))) := by
  dsimp only
  let g := chartParameter μ (i center-θ)
  obtain ⟨a,b,a0,a1,b0,b1,bound⟩ := chart_bound μ (i center-θ) mn cn
  obtain ⟨first,second⟩ := disk_sums i ci 1 π θ μ center evenConstant (by rwa [one_mul]) hm ht
    P.S P.G P.s0 P.inverse P.square P.D P.I v (SeventeenDiskHensel.sum_value P.D v) (SeventeenDiskHensel.sum_value P.I v)
  have bb := good_bound (1:K) π (by simp) pp (SeventeenDiskEvaluation.norm_two (K:=K))
  have ev := eval_power g (i v) (ib v) a0 b0 b1 bound 1
  refine ⟨by simpa only [pow_one] using ev,?_,?_,?_⟩
  · apply lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le (C:=a) ?_) a1
    intro k
    rw [norm_mul,norm_pow]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ib v))).trans
      (bound k)).trans (mul_le_of_le_one_right a0 (pow_le_one₀ b0 b1.le))
  · exact sum_substitution _ g (parameter_zero ..) a0 a1 b0 b1 bound
      (primitive_bound _ bb 2) (i v) (ib v) first
  · apply sum_substitution _ g (parameter_zero ..) a0 a1 b0 b1 bound _ (i v) (ib v) second
    simpa only [pow_zero,one_mul] using primitive_bound _ bb 0

omit [NormedAlgebra ℚ_[5] K] in
/-- The same good parameter and sign recover the original affine abscissa
and ordinate for every nonzero integral parameter. -/
theorem coordinates_at [IsAlgClosed K] (i : R →+* K) (inj : Function.Injective i) (ib : ∀ t, ‖i t‖≤1)
    (two : ‖(2:K)‖=1) (five : ‖(5:K)‖<1)
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i evenConstant) (hm : μ^2=θ*π)
    (pp : ‖π‖≤1) (mn : ‖μ‖<1) (cn : ‖i center-θ‖<1) (ne : μ≠0) {t : R} (tn : t≠0) :
    let s := seriesValue (chartParameter μ (i center-θ)) (i t)
    let b := seriesValue (goodReciprocal 1 π) s
    s≠0 ∧ ‖s‖<1 ∧ ‖b-1‖<1 ∧ θ+μ^2*s⁻¹^2=i center+(i t)⁻¹^2 ∧
      μ^5*(s^5*b)⁻¹=i (evenOrdinate t)/(i t)^5 ∧ ((s^5*b)⁻¹)^2=quintic 1 π (s⁻¹^2) 1 := by
  have h := congrArg i (SeventeenEvenSampleCharacter.ordinate_spec t).1
  simp only [evenRadicand,map_add,map_mul,map_pow,map_one] at h
  have close := (residue_zero_iff (evenOrdinate t-1)).mp (by rw [map_sub,map_one,(SeventeenEvenSampleCharacter.ordinate_spec t).2,sub_self])
  obtain ⟨sn,ss,_,bs,_,xx,yy,eq⟩ := signed_coordinates π θ μ (i center) (i evenConstant) (i t)
    (i (evenOrdinate t)) hp hm ht ne (fun e => tn (inj (e.trans (map_zero i).symm))) pp mn cn (ib t) two h
    (div_sign i ib five close)
  exact ⟨sn,ss,bs,xx,yy,eq⟩

end
end
end Proofs.Beal.SeventeenEvenGoodDisk
