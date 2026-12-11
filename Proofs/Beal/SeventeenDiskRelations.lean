module

public import Proofs.Beal.SeventeenClassCriterion
public import Proofs.Beal.SeventeenDiskHensel
public import Proofs.Beal.SeventeenGlobalIsogenyLift
public import Mathlib.GroupTheory.FreeAbelianGroup

/-! # The finite disk-divisor relation needed for the exponent-17 obstruction -/

@[expose] public section
namespace Proofs.Beal.SeventeenDiskRelations

open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenDiskPrimitives
open SeventeenOcticPrimitives SeventeenOcticSamples SeventeenDiskHensel
open SeventeenOcticJacobian SeventeenRamifiedGlobalStep SeventeenCurveLocalization
open SeventeenLocalCurveCharacter SeventeenLocalDivisionPoint PowerSeries
noncomputable section

local instance : Field (κ five) := Ideal.Quotient.field five

abbrev DiskSums := FreeAbelianGroup R

/-- The divisor class of the finite signed sum of points, based at infinity. -/
def divisor : DiskSums →+ OcticGroup := FreeAbelianGroup.lift point

/-- The integrals are summed with the same integer coefficients as the points. -/
def integrals {G : R⟦X⟧} (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0) :
    DiskSums →+ R × R := FreeAbelianGroup.lift (fun t => (D.value 0 t,I.value 0 t))

/-- Outstanding geometric assertion about actual divisor classes on this curve. -/
def ZeroIntegralsTorsion : Prop :=
  ∀ (S G : R⟦X⟧) (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0),
    constantCoeff S=1 → S*G=1 → S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 →
    ∀ z : DiskSums, integrals D I z=0 → IsOfFinAddOrder (divisor z)

/-- The former logarithm comparison supplies the finite relation by additivity
and its torsion kernel. Neither continuity field is used in this implication. -/
theorem of_logarithm {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    {oct : TopologicalSpace OcticGroup} (L : LogarithmInput W oct) : ZeroIntegralsTorsion := by
  intro S G D I s0 inv sq z hz
  have agree : L.logarithm.comp divisor=L.chart.comp (integrals D I) := by
    apply FreeAbelianGroup.lift_ext
    intro t
    simpa only [AddMonoidHom.comp_apply,divisor,integrals,FreeAbelianGroup.lift_apply_of] using
      L.coordinates S G D I s0 inv sq t
  apply L.torsion_kernel
  calc
    _ = L.chart (integrals D I z) := DFunLike.congr_fun agree z
    _ = 0 := by rw [hz,map_zero]

private def sampleSum (c : Fin 16 → ℕ) : DiskSums :=
  ∑ i, c i • FreeAbelianGroup.of (sample traceLift i)

private theorem cover {S G : R⟦X⟧} (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0)
    (s0 : constantCoeff S=1) (inv : S*G=1)
    (sq : S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10)
    (columns : ∀ i : Fin 16, reducePair (D.value 0 (sample traceLift i),I.value 0 (sample traceLift i))=columnPair i) :
    Function.Surjective (integrals D I) := by
  intro target
  obtain ⟨c,e,he⟩ := approximate _ columns target 1
  obtain ⟨z,_,hz⟩ := covers_first_lattice D I s0 inv sq (5*e) (dvd_mul_right _ _)
  use sampleSum c + (FreeAbelianGroup.of (z.2-z.1)+FreeAbelianGroup.of (1+z.1)-
    FreeAbelianGroup.of 0-FreeAbelianGroup.of 1)
  simp only [sampleSum,map_sum,map_nsmul,map_add,map_sub,integrals,FreeAbelianGroup.lift_apply_of]
  change _ + move D I z = target
  rw [hz]
  simpa only [pow_one,nsmul_eq_mul,Nat.cast_ofNat] using he.symm

private theorem weighted_reduction {G : R⟦X⟧} (D : IntegratedDifferential G 2)
    (I : IntegratedDifferential G 0)
    (columns : ∀ i : Fin 16, reducePair (D.value 0 (sample traceLift i),I.value 0 (sample traceLift i))=columnPair i) :
    reducePair (integrals D I (sampleSum fun i => weight i))=(0,1) := by
  simp only [sampleSum,map_sum,map_nsmul,integrals,FreeAbelianGroup.lift_apply_of,columns]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [nsmul_eq_mul]
    rw [←List.sum_ofFn]
    exact sample_residues.1
  · rw [Prod.snd_sum]
    simp only [nsmul_eq_mul]
    rw [←List.sum_ofFn]
    exact sample_residues.2

private def character := traceClass.comp (SeventeenCurveDescent.localCharacter.toAdditive.comp inclusion)

private theorem character_point (t : R) : character (point t)=ordinaryClass t := by
  change traceClass (SeventeenCurveDescent.localCharacter.toAdditive (inclusion (point t)))=_
  rw [point_value,trace_ordinary]

private theorem find_sum {S G : R⟦X⟧} (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0)
    (s0 : constantCoeff S=1) (inv : S*G=1) (sq : S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10)
    (columns : ∀ i : Fin 16, reducePair (D.value 0 (sample traceLift i),I.value 0 (sample traceLift i))=columnPair i)
    (target : R × R) (s : ℕ) (hs : ¬5∣s) (direction : reducePair target=(0,(s:κ five))) :
    ∃ z : DiskSums, integrals D I z=target ∧ character (divisor z)≠0 := by
  let base := s • sampleSum (fun i => weight i)
  have red : reducePair (target-integrals D I base)=0 := by
    rw [map_sub,sub_eq_zero,direction]
    simp only [base,map_nsmul,weighted_reduction D I columns]
    exact Prod.ext (smul_zero s).symm (by change _=s • (1:κ five); rw [nsmul_eq_mul,mul_one])
  obtain ⟨a,ha⟩ := (residue_zero_iff _).mp (congrArg Prod.fst red)
  obtain ⟨b,hb⟩ := (residue_zero_iff _).mp (congrArg Prod.snd red)
  have eq : target-integrals D I base=(5:ℕ) • (a,b) :=
    Prod.ext (by simpa [nsmul_eq_mul] using ha) (by simpa [nsmul_eq_mul] using hb)
  obtain ⟨v,hv⟩ := cover D I s0 inv sq columns (a,b)
  refine ⟨base+(5:ℕ) • v,?_,?_⟩
  · rw [map_add,map_nsmul _ 5,hv,←eq]
    abel
  · simp only [base,sampleSum,map_add,map_nsmul,map_sum,exponent,divisor,
      FreeAbelianGroup.lift_apply_of,character_point]
    intro h
    exact ordinary_weighted_nonzero s hs ((_root_.add_zero (s • ∑ i : Fin 16,
      weight i • ordinaryClass (sample traceLift i))).symm.trans h)

/-- The local disk proof uses arithmetic only to force trace zero on
a local class whose multiple by a power of five is global. -/
theorem ramified_odd_excluded_of_global_trace (relations : ZeroIntegralsTorsion)
    (globalTrace : ∀ (m : ℕ) (q : SeventeenRotationKernel.LocalGroup),
      (5^m:ℕ) • q∈Set.range localize.toAdditive → traceClass (SeventeenCurveDescent.localCharacter.toAdditive q)=0)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (ram : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) : a^17+b^17≠c^5 := by
  intro equation
  obtain ⟨S,G,D,I,s0,inv,sq,samples,u,n,m,w,p,_,_,un,hn,_,ord,hd,hi,dr,ir,nonzero⟩ :=
    solution_and_samples nz prim equation ram odd
  let T := (u:R)*(p.unit:R)
  let V := (n:R)*(p.unit:R)
  let target : R × R := (D.value m V,I.value m V)
  let s := (tangentScalar a n).val
  have cast_s : (s:κ five)=ZMod.castHom (dvd_refl 5) (κ five) (tangentScalar a n) := by
    rw [←map_natCast (ZMod.castHom (dvd_refl 5) (κ five)) s]
    exact congrArg _ (ZMod.natCast_zmod_val _)
  have hs : ¬5 ∣ s := fun h => nonzero (cast_s.symm.trans ((CharP.cast_eq_zero_iff _ 5 s).mpr h))
  obtain ⟨z,hz,hc⟩ := find_sum D I s0 inv sq (fun i => Prod.ext (samples (sample traceLift i)).1
    (samples (sample traceLift i)).2) target s hs (Prod.ext dr (ir.trans cast_s.symm))
  have coords : integrals D I (FreeAbelianGroup.of T)=(5^m:ℕ) • target := by
    apply Prod.ext
    · change _=(5^m:ℕ) • D.value m V
      simpa only [integrals,FreeAbelianGroup.lift_apply_of,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hd.symm
    · change _=(5^m:ℕ) • I.value m V
      simpa only [integrals,FreeAbelianGroup.lift_apply_of,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hi.symm
  have finite := relations S G D I s0 inv sq (FreeAbelianGroup.of T-(5^m:ℕ) • z)
    (by rw [map_sub,map_nsmul,hz,coords,sub_self])
  let quotient := QuotientAddGroup.mk' (AddCommGroup.torsion OcticGroup)
  have torsion : point T-(5^m:ℕ) • divisor z ∈ AddCommGroup.torsion OcticGroup := by
    apply (AddCommGroup.mem_torsion _).mpr
    simpa only [map_sub,map_nsmul,divisor,FreeAbelianGroup.lift_apply_of] using finite
  have eq : quotient (point T)=(5^m:ℕ) • quotient (divisor z) := by
    rw [←map_nsmul,←sub_eq_zero,←map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr torsion
  obtain ⟨q,hq,hc'⟩ := SeventeenLocalInterpolation.exact_root (L:=OcticGroup) (W:=OcticGroup ⧸ AddCommGroup.torsion OcticGroup) (V:=Classes) quotient character exponent
    octic_five_injective (fun x hx => (AddCommGroup.mem_torsion _).mp ((QuotientAddGroup.eq_zero_iff _).mp hx)) (point T) (divisor z) m eq
  apply hc
  rw [←hc']
  apply globalTrace m
  rw [←map_nsmul,hq,point_maps]
  have une : u≠0 := un ▸ mul_ne_zero (pow_ne_zero _ (by decide)) (fun e => hn (e ▸ dvd_zero _))
  obtain ⟨hx,hy⟩ := integer_coordinates p une ord
  obtain ⟨v,hv⟩ := rational_disk T w u (a-b) une hx (by simpa only [Int.cast_sub] using hy)
  exact ⟨Additive.ofMul v,congrArg Additive.ofMul hv⟩

/-- The two remaining inputs are the torsion criterion for disk divisors and
vanishing of the j-inverted fifth torsion in the conductor-85 class group. -/
theorem ramified_odd_excluded (relations : ZeroIntegralsTorsion)
    (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (ram : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) : a^17+b^17≠c^5 :=
  ramified_odd_excluded_of_global_trace relations
    (SeventeenClassCriterion.trace_zero (geometry SeventeenGlobalIsogenyLift.global_input) classes) nz prim ram odd

/-- Recover the earlier two-relation formulation via the actual ideal-class criterion. -/
theorem ramified_odd_excluded_of_classical_relations (relations : ZeroIntegralsTorsion)
    (stick : SeventeenStickelberger.StickelbergerRelation) (realNorm : SeventeenStickelberger.RealNormRelation)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (ram : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) : a^17+b^17≠c^5 :=
  ramified_odd_excluded relations (SeventeenClassCriterion.of_classical_relations stick realNorm) nz prim ram odd

end
end Proofs.Beal.SeventeenDiskRelations
