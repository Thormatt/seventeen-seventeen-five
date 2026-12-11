module

public import Proofs.Beal.SeventeenOddUnramifiedDescent
public import Proofs.Beal.SeventeenEvenDiskTorsion
import all Proofs.Beal.SeventeenOcticDiskTorsion
public import Proofs.Beal.SeventeenOcticDiskTorsion
import all Proofs.Beal.SeventeenGoodModelEmbedding
import all Proofs.Beal.SeventeenDiskEvaluation
import all Proofs.Beal.SeventeenDiskHensel
import all Proofs.Beal.SeventeenSignedGoodPoint
import Mathlib.Tactic

/-! # The signature (17,17,5) under the conductor-85 ideal-class criterion -/

@[expose] public section
namespace Proofs.Beal.SeventeenClassConditional
open PowerSeries SeventeenOddUnramifiedDisk SeventeenOddUnramifiedSamples
open SeventeenDiskEvaluation SeventeenAbelDiskPullback SeventeenGoodModelEmbedding
open SeventeenOcticPrimitives SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenDiskPrimitives
open SeventeenReductionCharts SeventeenSignedGoodPoint
noncomputable section
attribute [local instance] SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs

theorem twist_unit : IsUnit twist := by
  have h := SeventeenGoodModelEmbedding.constant_unit
  rw [old_constant] at h
  exact ((Commute.all _ _).isUnit_mul_iff.mp h).2

private theorem center_near {θ : ℂ_[5]} (root : θ^5= -embedding twist) (ht : ‖θ‖≤1) :
    ‖embedding xOrigin-θ‖<1 := by
  let w : V := ⟨θ,(mem_integers _).mpr ht⟩
  let o := lift xOrigin
  have hw : w^5= -lift twist := Subtype.ext root
  obtain ⟨q,hq⟩ := (residue_zero_iff (xOrigin^5+twist)).mp (by
    rw [map_add,map_pow,center_fifth,neg_add_cancel])
  have eq := congrArg lift hq
  simp only [map_add,map_pow,map_mul,map_ofNat] at eq
  have div : (o-w)^5∈J^1 := by
    rw [pow_one,Ideal.mem_span_singleton]
    refine ⟨lift q-o*w*(o-w)*(o^2-o*w+w^2),?_⟩
    dsimp [o]
    linear_combination eq-hw
  have h := (precision _ 1).mp div
  change ‖(embedding xOrigin-θ)^5‖≤_ at h
  rw [norm_pow,pow_one,five_norm] at h
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : 5≠0)).mp (h.trans_lt (by norm_num))

theorem parameters : ∃ π θ μ : ℂ_[5], π^4=5 ∧ θ^5= -embedding twist ∧ μ^2=θ*π ∧
    ‖π‖<1 ∧ ‖θ‖=1 ∧ μ≠0 ∧ ‖μ‖<1 ∧ ‖embedding xOrigin-θ‖<1 := by
  obtain ⟨π,_,_,hp,_,_,p1,_⟩ := SeventeenGoodModelEmbedding.parameters
  obtain ⟨θ,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-embedding twist) (by decide : 0<5)
  obtain ⟨μ,hm⟩ := IsAlgClosed.exists_pow_nat_eq (θ*π) (by decide : 0<2)
  have dn : ‖embedding twist‖=1 := by simpa only [twist_unit.unit_spec] using unit_norm twist_unit.unit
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
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i twist) (hm : μ^2=θ*π)
    (pp : ‖π‖≤1) (mn : ‖μ‖<1) (cn : ‖i xOrigin-θ‖<1) (P : Primitives) (v : R) :
    let g := chartParameter μ (i xOrigin-θ)
    let s := seriesValue g (i v)
    let B := goodReciprocal 1 π
    HasSum (fun n => coeff n g*i v^n) s ∧ ‖s‖<1 ∧
    HasSum (fun n => coeff n (integral (X^2*B))*s^n) (μ^3*i (P.D.value 0 v)) ∧
    HasSum (fun n => coeff n (integral B)*s^n) (μ*(i (P.I.value 0 v)+(i xOrigin-θ)*i (P.D.value 0 v))) := by
  dsimp only
  let g := chartParameter μ (i xOrigin-θ)
  obtain ⟨a,b,a0,a1,b0,b1,bound⟩ := chart_bound μ (i xOrigin-θ) mn cn
  obtain ⟨first,second⟩ := disk_sums i ci 1 π θ μ xOrigin twist (by rwa [one_mul]) hm ht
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
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i twist) (hm : μ^2=θ*π)
    (pp : ‖π‖≤1) (mn : ‖μ‖<1) (cn : ‖i xOrigin-θ‖<1) (ne : μ≠0) {t : R} (tn : t≠0) :
    let s := seriesValue (chartParameter μ (i xOrigin-θ)) (i t)
    let b := seriesValue (goodReciprocal 1 π) s
    s≠0 ∧ ‖s‖<1 ∧ ‖b-1‖<1 ∧ θ+μ^2*s⁻¹^2=i xOrigin+(i t)⁻¹^2 ∧
      μ^5*(s^5*b)⁻¹=i (signedY t)/(i t)^5 ∧ ((s^5*b)⁻¹)^2=quintic 1 π (s⁻¹^2) 1 := by
  have h := congrArg i (signedY_spec t).1
  simp only [rad,map_add,map_mul,map_pow,map_one] at h
  have close := (residue_zero_iff (signedY t-1)).mp (by rw [map_sub,map_one,(signedY_spec t).2,sub_self])
  obtain ⟨sn,ss,_,bs,_,xx,yy,eq⟩ := signed_coordinates π θ μ (i xOrigin) (i twist) (i t)
    (i (signedY t)) hp hm ht ne (fun e => tn (inj (e.trans (map_zero i).symm))) pp mn cn (ib t) two h
    (div_sign i ib five close)
  exact ⟨sn,ss,bs,xx,yy,eq⟩

end
open PowerSeries SeventeenGoodDiskPoints SeventeenGoodDiskTorsion SeventeenIntegratedAddition
open SeventeenEvaluatedAddition SeventeenOrdinaryPrimitives SeventeenGoodModelEmbedding
open SeventeenChartClassAddition SeventeenDiskEvaluation SeventeenAbelDiskPullback
open SeventeenDiskPrimitives SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticJacobian
open SeventeenReductionCharts SeventeenCurveDescent SeventeenOcticPrimitives SeventeenCurveLocalization
open SeventeenOddUnramifiedDisk SeventeenDiskRelations
open SeventeenOddUnramifiedLocalization SeventeenOddUnramifiedDescent SeventeenSignedGoodPoint
attribute [local instance] SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs

def octParam : Octic := whole twist
theorem oct_small : fieldInclusion octParam=localParam :=
  (field_whole _).trans local_param_value.symm
theorem oct_ne : octParam≠0 := fun h => local_nonsquare 0 (by rw [←oct_small,h,map_zero]; simp)
instance octDed : IsDedekindDomain (Cover octParam) := cover_dedekind oct_ne
abbrev OctGroup := Additive (ClassGroup (Cover octParam))

def octX (t : R) : Octic := whole xOrigin+(whole t)⁻¹^2
def octY (t : R) : Octic := whole (signedY t)/(whole t)^5

theorem oct_equation {t : R} (nt : t≠0) : (octX t)^5=(octY t)^2-octParam := by
  apply fieldInclusion.injective
  simpa only [octX,octY,map_add,map_sub,map_pow,map_div₀,map_inv₀,field_whole,oct_small,coordX,coordY]
    using equation nt

def octPoint (t : R) : OctGroup := by
  classical
  exact Additive.ofMul (if h : t=0 then 1 else pointIdealClass (octX t) (octY t) (oct_equation h))

def toSmall : OctGroup →+ Local := (classMap fieldInclusion oct_small).toAdditive

theorem point_small (t : R) : toSmall (octPoint t)=SeventeenOddUnramifiedLocalization.point t := by
  classical
  apply (Additive.toMul (α:=ClassGroup (Cover localParam))).injective
  by_cases nt : t=0
  · subst t; simp [toSmall,octPoint,SeventeenOddUnramifiedLocalization.point]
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
    (π θ μ : K) (hp : π^4=5) (ht : θ^5= -i twist) (hm : μ^2=θ*π)
    (pp : ‖π‖<1) (mn : ‖μ‖<1) (cn : ‖i xOrigin-θ‖<1) (ne : μ≠0)
    (branches : ∀ p : IntRing K, ‖SeventeenSignedGoodPoint.inc p‖<1 →
      ∃ y z : IntRing K, ∃ B : Branch p 2 y, ∃ D : Branch p 3 z,
        Set.InjOn (chart 2 3 B.density D.density) {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4})
    (P : Primitives) (z : DiskSums) (zero : integrals P.D P.I z=0) :
    IsOfFinAddOrder (FreeAbelianGroup.lift octPoint z) := by
  classical
  let : IsDedekindDomain (Curve octParam) := ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr oct_ne)
  let d := i twist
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
  let v := fun t => seriesValue (chartParameter μ (i xOrigin-θ)) (i t)
  let tag := fun t => lift (octPoint t)
  have iinj : Function.Injective i := by
    intro x y h
    apply IsFractionRing.injective R Octic
    apply f.injective
    simpa only [fw] using h
  have signed (a : R) (ha : a∈l++r) :
      v a≠0 ∧ ‖v a‖<1 ∧ ∃ hc, tag a=M.point ((v a)⁻¹^2) (SeventeenGoodDiskPoints.ordinate p (v a)) hc := by
    have nt := ns a ha
    obtain ⟨sn,ss,_,xx,yy,hc⟩ := SeventeenClassConditional.coordinates_at i iinj ib two five π θ μ hp ht hm pp.le mn cn ne nt
    refine ⟨sn,ss,hc,?_⟩
    apply (Additive.toMul (α:=ClassGroup (Cover d))).injective
    change classMap f fd (if _ : a=0 then 1 else _) = pointIdealClass _ _ _
    rw [dite_eq_right nt]
    apply point_class_map f fd _ _ (oct_equation nt)
    · simpa only [octX,map_pow,map_add,map_inv₀,fw] using xx.symm
    · rw [show M.μ = μ from rfl]
      simp only [SeventeenGoodDiskPoints.ordinate,show SeventeenSignedGoodPoint.inc p=π from rfl,octY,map_div₀,map_pow,fw]
      exact yy.symm
  let h := SeventeenOcticDiskTorsion.changeReadings i μ (i xOrigin-θ)
  let g := fun t => (goodValue π 2 (v t),goodValue π 0 (v t))
  have reads (t : R) : h (coords t)=g t := by
    obtain ⟨_,_,e₁,e₂⟩ := SeventeenClassConditional.readings_at i ci ib π θ μ hp ht hm pp.le mn cn P t
    apply Prod.ext e₁.tsum_eq.symm
    change μ*(i (P.I.value 0 t)+(i xOrigin-θ)*i (P.D.value 0 t))=goodValue π 0 (v t)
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
    obtain ⟨π,θ,μ,hp,ht,hm,pp,_,ne,mn,cn⟩ := SeventeenClassConditional.parameters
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
  have matchPoints : toSmall.comp (FreeAbelianGroup.lift octPoint)=SeventeenOddUnramifiedLocalization.divisor := by
    apply FreeAbelianGroup.lift_ext (β:=Local)
    intro t
    simpa only [AddMonoidHom.comp_apply,FreeAbelianGroup.lift_apply_of,SeventeenOddUnramifiedLocalization.divisor] using point_small t
  obtain ⟨n,nn,ann⟩ := fin.exists_nsmul_eq_zero
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n,nn,?_⟩
  rw [←DFunLike.congr_fun matchPoints z,AddMonoidHom.comp_apply,←map_nsmul,ann,map_zero]

/-- All primitive nonzero integer solutions of the full signature are excluded
under just the conductor-85 class condition. -/
theorem integer_excluded (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) : a^17+b^17≠c^5 := by
  intro eq
  obtain ⟨odd,away⟩ := SeventeenEvenDiskTorsion.remaining_branch classes nz prim eq
  exact SeventeenOddUnramifiedDescent.excluded classes local_torsion prim away odd eq

/-- The positive-natural specialization in the format used by formal-conjectures. -/
theorem common_divisor (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {A B C : ℕ} (ha : A≠0) (hb : B≠0) (hc : C≠0) (eq : A^17+B^17=C^5) :
    1 < Finset.gcd {A,B,C} id := by
  have hn : A.gcd (B.gcd C) ≠ 0 := fun h => ha ((Nat.gcd_eq_zero_iff.mp h).1)
  have h1 : A.gcd (B.gcd C) ≠ 1 := by
    intro hg
    apply integer_excluded classes (a:=(A:ℤ)) (b:=(B:ℤ)) (c:=(C:ℤ))
    · exact_mod_cast mul_ne_zero (mul_ne_zero ha hb) hc
    · change (A.gcd B).gcd C=1
      rwa [Nat.gcd_assoc]
    · exact_mod_cast eq
  simpa [Finset.gcd_insert,Finset.gcd_singleton,gcd_eq_nat_gcd] using (show 1 < A.gcd (B.gcd C) by omega)

end
end Proofs.Beal.SeventeenClassConditional
