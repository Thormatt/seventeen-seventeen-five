module

public import Proofs.Beal.SeventeenEvenGoodDisk
import all Proofs.Beal.SeventeenOcticDiskTorsion
import all Proofs.Beal.SeventeenSignedGoodPoint
import Mathlib.Tactic

/-! # The even integer endpoint under the conductor-85 class criterion -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenDiskTorsion
open PowerSeries SeventeenGoodDiskPoints SeventeenGoodDiskTorsion SeventeenIntegratedAddition
open SeventeenEvaluatedAddition SeventeenOrdinaryPrimitives SeventeenGoodModelEmbedding
open SeventeenChartClassAddition SeventeenDiskEvaluation SeventeenAbelDiskPullback
open SeventeenDiskPrimitives SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticJacobian
open SeventeenReductionCharts SeventeenCurveDescent SeventeenOcticPrimitives SeventeenCurveLocalization
open SeventeenEvenEndpoint SeventeenEvenDiskDifference SeventeenEvenSampleCharacter SeventeenDiskRelations
open SeventeenEvenLocalization SeventeenEvenIteratedDescent SeventeenSignedGoodPoint
noncomputable section
attribute [local instance] SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs

def octParam : Octic := whole evenConstant
theorem oct_small : fieldInclusion octParam=localParam :=
  (field_whole _).trans local_param_value.symm
theorem oct_ne : octParam≠0 := fun h => local_nonsquare 0 (by rw [←oct_small,h,map_zero]; simp)
instance octDed : IsDedekindDomain (Cover octParam) := cover_dedekind oct_ne
abbrev OctGroup := Additive (ClassGroup (Cover octParam))

def octX (t : R) : Octic := whole center+(whole t)⁻¹^2
def octY (t : R) : Octic := whole (evenOrdinate t)/(whole t)^5

theorem oct_equation {t : R} (nt : t≠0) : (octX t)^5=(octY t)^2-octParam := by
  apply fieldInclusion.injective
  simpa only [octX,octY,map_add,map_sub,map_pow,map_div₀,map_inv₀,field_whole,oct_small,coordX,coordY]
    using equation nt

def octPoint (t : R) : OctGroup := by
  classical
  exact Additive.ofMul (if h : t=0 then 1 else pointIdealClass (octX t) (octY t) (oct_equation h))

def toSmall : OctGroup →+ Local := (classMap fieldInclusion oct_small).toAdditive

theorem point_small (t : R) : toSmall (octPoint t)=SeventeenEvenLocalization.point t := by
  classical
  apply (Additive.toMul (α:=ClassGroup (Cover localParam))).injective
  by_cases nt : t=0
  · subst t; simp [toSmall,octPoint,SeventeenEvenLocalization.point]
  · change classMap fieldInclusion oct_small (if _ : t=0 then 1 else _)=(if _ : t=0 then 1 else _)
    rw [dite_eq_right nt,dite_eq_right nt]
    apply point_class_map fieldInclusion oct_small _ _ (oct_equation nt)
    · simp only [octX,coordX,map_add,map_pow,map_inv₀,field_whole]
    · simp only [octY,coordY,map_div₀,map_pow,field_whole]

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [NormedAlgebra ℚ_[5] K] [IsAlgClosed K] [CompleteSpace K]

private theorem on_model (i : R →+* K) (f : Octic →+* K) (fw : ∀ t, f (whole t)=i t)
    (ci : Continuous i) (ib : ∀ t, ‖i t‖≤1) (two : ‖(2:K)‖=1) (five : ‖(5:K)‖<1)
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i evenConstant) (hm : μ^2=θ*π)
    (pp : ‖π‖<1) (mn : ‖μ‖<1) (cn : ‖i center-θ‖<1) (ne : μ≠0)
    (branches : ∀ p : IntRing K, ‖inc p‖<1 →
      ∃ y z : IntRing K, ∃ B : Branch p 2 y, ∃ D : Branch p 3 z,
        Set.InjOn (chart 2 3 B.density D.density) {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4})
    (P : Primitives) (z : DiskSums) (zero : integrals P.D P.I z=0) :
    IsOfFinAddOrder (FreeAbelianGroup.lift octPoint z) := by
  classical
  let : IsDedekindDomain (Curve octParam) := ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr oct_ne)
  let d := i evenConstant
  have fd : f octParam=d := fw _
  have dn : d≠0 := fd ▸ (map_ne_zero f).mpr oct_ne
  let : IsDedekindDomain (Cover d) := cover_dedekind dn
  let : IsDedekindDomain (Curve d) := ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr dn)
  let lift : OctGroup →+ Additive (ClassGroup (Cover d)) := (classMap f fd).toAdditive
  have inj : Function.Injective lift := fun _ _ e => Additive.toMul.injective
    (classMap_injective f fd dn (congrArg Additive.toMul e))
  let p : IntRing K := ⟨π,pp.le⟩
  let M : Model p d := ⟨θ,μ,hp,hm,ht,ne⟩
  obtain ⟨F,H,invert⟩ := frame_of_branches p two (branches p pp)
  let coords (t : R) := (P.D.value 0 t,P.I.value 0 t)
  have c0 : coords 0=0 := by simp [coords,IntegratedDifferential.value]
  have p0 : octPoint 0=0 := by simp [octPoint]
  obtain ⟨l,r,ns,divs,vals⟩ := SeventeenOcticDiskTorsion.split_sums octPoint coords p0 c0 z
  have eq : (l.map coords).sum=(r.map coords).sum := sub_eq_zero.mp (vals.symm.trans zero)
  let v := fun t => seriesValue (chartParameter μ (i center-θ)) (i t)
  let tag := fun t => lift (octPoint t)
  have iinj : Function.Injective i := by
    intro x y h
    apply IsFractionRing.injective R Octic
    apply f.injective
    simpa only [fw] using h
  have signed (a : R) (ha : a∈l++r) :
      v a≠0 ∧ ‖v a‖<1 ∧ ∃ hc, tag a=M.point ((v a)⁻¹^2) (SeventeenGoodDiskPoints.ordinate p (v a)) hc := by
    have nt := ns a ha
    obtain ⟨sn,ss,_,xx,yy,hc⟩ := SeventeenEvenGoodDisk.coordinates_at i iinj ib two five π θ μ hp ht hm pp.le mn cn ne nt
    refine ⟨sn,ss,hc,?_⟩
    apply (Additive.toMul (α:=ClassGroup (Cover d))).injective
    change classMap f fd (if _ : a=0 then 1 else _) = pointIdealClass _ _ _
    rw [dite_eq_right nt]
    apply point_class_map f fd _ _ (oct_equation nt)
    · simpa only [octX,map_pow,map_add,map_inv₀,fw] using xx.symm
    · rw [show M.μ = μ from rfl]
      simp only [SeventeenGoodDiskPoints.ordinate,show inc p=π from rfl,octY,map_div₀,map_pow,fw]
      exact yy.symm
  let h := SeventeenOcticDiskTorsion.changeReadings i μ (i center-θ)
  let g := fun t => (goodValue π 2 (v t),goodValue π 0 (v t))
  have reads (t : R) : h (coords t)=g t := by
    obtain ⟨_,_,e₁,e₂⟩ := SeventeenEvenGoodDisk.readings_at i ci ib π θ μ hp ht hm pp.le mn cn P t
    apply Prod.ext e₁.tsum_eq.symm
    change μ*(i (P.I.value 0 t)+(i center-θ)*i (P.D.value 0 t))=goodValue π 0 (v t)
    rw [goodValue,pow_zero,one_mul]
    exact e₂.tsum_eq.symm
  have agree := (SeventeenOcticDiskTorsion.mapped_sum h coords g reads l).symm.trans
    ((congrArg h eq).trans (SeventeenOcticDiskTorsion.mapped_sum h coords g reads r))
  have tors := points_torsion M dn H invert five l r v tag signed agree
  have fin : IsOfFinAddOrder (lift (FreeAbelianGroup.lift octPoint z)) := by
    rw [divs,map_sub,SeventeenOcticDiskTorsion.mapped_sum lift octPoint tag (fun _ => rfl) l,
      SeventeenOcticDiskTorsion.mapped_sum lift octPoint tag (fun _ => rfl) r]
    exact tors
  obtain ⟨n,hn,ann⟩ := fin.exists_nsmul_eq_zero
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,inj (by rwa [map_nsmul,map_zero])⟩

end

theorem local_torsion : TorsionComparison := by
  intro P z hz
  have fin : IsOfFinAddOrder (FreeAbelianGroup.lift octPoint z) := by
    obtain ⟨π,θ,μ,hp,ht,hm,pp,_,ne,mn,cn⟩ := SeventeenEvenGoodDisk.parameters
    apply on_model embedding fieldMap fieldMap_whole embedding_continuous bounded _ _ π θ μ hp ht hm pp mn cn ne _ P z hz
    · as_aux_lemma =>
        rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 2,norm_algebraMap']
        exact (Padic.norm_natCast_eq_one_iff (p:=5) (n:=2)).mpr (by decide)
    · as_aux_lemma =>
        rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 5,norm_algebraMap']
        have h : ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ := Padic.norm_p (p:=5)
        rw [h]
        norm_num
    · as_aux_lemma => exact SeventeenOcticDiskTorsion.ordinary_at SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs
  have matchPoints : toSmall.comp (FreeAbelianGroup.lift octPoint)=SeventeenEvenLocalization.divisor := by
    apply FreeAbelianGroup.lift_ext (β:=Local)
    intro t
    simpa only [AddMonoidHom.comp_apply,FreeAbelianGroup.lift_apply_of,SeventeenEvenLocalization.divisor] using point_small t
  obtain ⟨n,nn,ann⟩ := fin.exists_nsmul_eq_zero
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n,nn,?_⟩
  rw [←DFunLike.congr_fun matchPoints z,AddMonoidHom.comp_apply,←map_nsmul,ann,map_zero]

/-- Only the conductor-85 arithmetic condition is assumed. -/
theorem even_excluded (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (even : (2:ℤ)∣a*b) :
    a^17+b^17≠c^5 := SeventeenEvenIteratedDescent.even_excluded classes local_torsion nz prim even

/-- Under the same arithmetic condition, any nonzero primitive solution
must have two odd bases and their sum prime to seventeen. -/
theorem remaining_branch (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (eq : a^17+b^17=c^5) :
    ¬(2:ℤ)∣a*b ∧ ¬(17:ℤ)∣a+b := by
  have odd := fun h => even_excluded classes nz prim h eq
  exact ⟨odd,fun h => SeventeenOcticDiskTorsion.ramified_excluded classes nz prim h odd eq⟩

end
end Proofs.Beal.SeventeenEvenDiskTorsion
