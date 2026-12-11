module

public import Proofs.Beal.SeventeenReducedCharacter
public import Proofs.Beal.SeventeenGoodModelEmbedding
public import Proofs.Beal.SeventeenGoodDiskAddition

/-! # Interpolation in the ideal class group of the actual octic curve -/

@[expose] public section
namespace Proofs.Beal.SeventeenChartClassAddition

open Polynomial ElevenAffineRing ElevenMumfordReduce SeventeenCurveDescent SeventeenCurveLocalization
open SeventeenRotationKernel SeventeenReducedCharacter SeventeenOcticJacobian
open scoped nonZeroDivisors
noncomputable section
variable {k : Type*} [Field k] {d : k}

private theorem span_product {A : Type*} [CommRing A] (p q z : A) (cop : IsCoprime p q) :
    Ideal.span {p,z} * Ideal.span {q,z} = Ideal.span {p*q,z} := by
  let I : Ideal A := Ideal.span {p,z}
  let J : Ideal A := Ideal.span {q,z}
  let H : Ideal A := Ideal.span {p*q,z}
  have pi : p∈I := Ideal.subset_span (by simp)
  have qj : q∈J := Ideal.subset_span (by simp)
  have zi : z∈I := Ideal.subset_span (by simp)
  have zj : z∈J := Ideal.subset_span (by simp)
  have zh : z∈H := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro a (rfl|rfl|rfl|rfl)
    · exact Ideal.subset_span (by simp)
    · exact H.mul_mem_left _ zh
    · exact H.mul_mem_right _ zh
    · exact H.mul_mem_left _ zh
  · apply Ideal.span_le.mpr
    rintro a (rfl|rfl)
    · exact Ideal.mul_mem_mul pi qj
    obtain ⟨r,s,h⟩ := cop
    have e : a=r*(p*a)+s*(a*q) := by linear_combination -a*h
    change a∈I*J
    rw [e]
    exact (I*J).add_mem ((I*J).mul_mem_left _ (Ideal.mul_mem_mul pi zj))
      ((I*J).mul_mem_left _ (Ideal.mul_mem_mul zi qj))

variable [IsDedekindDomain (Curve d)] [IsDedekindDomain (Cover d)]

private theorem pair_mk (p v : k[X]) : pairClass d p v=ClassGroup.mk0 (graphIdeal d p v) := by
  rw [pairClass,mumfordClass,ClassGroup.mulEquiv_mk0]
  rfl

private theorem pair_product (p q v : k[X]) (cop : IsCoprime p q) :
    pairClass d (p*q) v=pairClass d p v*pairClass d q v := by
  rw [pair_mk,pair_mk,pair_mk,←map_mul]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change graph d (p*q) v=graph d p v*graph d q v
  simp only [graph_span,map_mul]
  exact (span_product _ _ _ (cop.map (atX d))).symm

private theorem pair_one (v : k[X]) : pairClass d 1 v=1 := by
  rw [pair_mk,ClassGroup.mk0_eq_one_iff]
  change (graph d 1 v).IsPrincipal
  simp only [graph_span,map_one,Ideal.span_insert,Ideal.span_singleton_one,top_sup_eq]
  exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩

private theorem pair_linear (a : k) (v : k[X]) (hc : a^5=(v.eval a)^2-d) :
    pairClass d (X-C a) v=pointIdealClass a (v.eval a) hc := by
  rw [pair_mk,pointIdealClass]
  apply congrArg ClassGroup.mk0
  exact Subtype.ext (graph_linear a v hc)

private theorem pair_finset {ι : Type*} (a : ι → k) (inj : Function.Injective a)
    (s : Finset ι) (v : k[X]) :
    pairClass d (∏ j ∈ s, (X-C (a j))) v=∏ j ∈ s, pairClass d (X-C (a j)) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_one]
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    rw [pair_product,ih]
    exact IsCoprime.prod_right fun i hi => pairwise_coprime_X_sub_C inj (fun e => hj (e ▸ hi))

omit [IsDedekindDomain (Curve d)] [IsDedekindDomain (Cover d)] in
private theorem quadratic_graph_factors (a : Fin 5 → k) (inj : Function.Injective a) (v : k[X])
    (deg : v.natDegree≤2) (hc : ∀ i, (a i)^5=(v.eval (a i))^2-d) :
    branchPolynomial (-d)-v^2=∏ i, (X-C (a i)) := by
  have low : (v^2).natDegree<5 := by rw [natDegree_pow]; omega
  have less : (v^2).degree<(branchPolynomial (-d)).degree := by
    rw [branchPolynomial,degree_X_pow_sub_C (by decide : 0<5)]
    exact (degree_le_natDegree.trans_lt (by exact_mod_cast low))
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C a _)
    ((monic_X_pow_sub_C _ (by decide : 5≠0)).sub_of_left less)
  · apply Finset.prod_dvd_of_coprime (fun i _ j _ h => pairwise_coprime_X_sub_C inj h)
    intro i _
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C]
    linear_combination hc i
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [branchPolynomial] using low),
      natDegree_X_pow_sub_C,natDegree_finsetProd_X_sub_C_eq_card]
    simp

/-- The five points cut out by a quadratic interpolant have trivial product
in the actual affine ideal class group. The finite indexing retains the sign
of each ordinate; the pole of the interpolant at infinity has been removed. -/
theorem quadratic_principal [CharZero k] (dn : d≠0) (a : Fin 5 → k) (inj : Function.Injective a)
    (v : k[X]) (deg : v.natDegree≤2) (hc : ∀ i, (a i)^5=(v.eval (a i))^2-d) :
    (∏ i, pointIdealClass (a i) (v.eval (a i)) (hc i))=1 := by
  have factors := quadratic_graph_factors a inj v deg hc
  have mul := mumfordClass_mul (branchPolynomial_squarefree (neg_ne_zero.mpr dn)) two_ne_zero
    (u:=∏ i, (X-C (a i))) (u':=1) (v:=v) (by rwa [mul_one,eq_comm])
  have h := congrArg (ClassGroup.mulEquiv (curveEquiv d).symm) mul
  simp only [map_mul,map_one] at h
  change pairClass d _ v * pairClass d 1 v=1 at h
  simpa only [pair_one,mul_one,pair_finset a inj, pair_linear _ v (hc _)] using h

/-- Hyperelliptic conjugation negates the class of an ordinary point. -/
theorem point_pair [CharZero k] (dn : d≠0) (a b : k) (hc : a^5=b^2-d) :
    pointIdealClass a b hc * pointIdealClass a (-b) (by rw [neg_sq]; exact hc)=1 := by
  let p : k[X] := X-C a
  let v : k[X] := C b
  have dvd : p∣branchPolynomial (-d)-v^2 := by
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot.def,branchPolynomial,eval_sub,eval_pow,eval_X,eval_C,v]
    linear_combination hc
  obtain ⟨w,hw⟩ := dvd
  have rel := mumfordClass_mul_conj (branchPolynomial_squarefree (neg_ne_zero.mpr dn)) two_ne_zero hw.symm
  have e := congrArg (ClassGroup.mulEquiv (curveEquiv d).symm) rel
  simp only [map_mul,map_one] at e
  change pairClass d p v*pairClass d p (-v)=1 at e
  rw [pair_linear _ _ (by simpa [v] using hc),pair_linear _ _ (by simpa [v] using hc)] at e
  simpa [v] using e


open SeventeenReductionCharts

private def oldPolynomial (θ μ : k) (v : k[X]) : k[X] :=
  C (μ^5)*v.comp (C ((μ^2)⁻¹)*(X-C θ))

private theorem old_eval (θ μ x : k) (hn : μ≠0) (v : k[X]) :
    (oldPolynomial θ μ v).eval (θ+μ^2*x)=μ^5*v.eval x := by
  simp only [oldPolynomial,eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  rw [show (μ^2)⁻¹*(θ+μ^2*x-θ)=x by field_simp; ring]

private theorem old_degree (θ μ : k) (v : k[X]) (hv : v.natDegree≤2) :
    (oldPolynomial θ μ v).natDegree≤2 := by
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_comp_le.trans
  have h : (C ((μ^2)⁻¹)*(X-C θ)).natDegree≤1 := (natDegree_C_mul_le ..).trans (by simp)
  simpa only [mul_one] using Nat.mul_le_mul hv h

theorem model_equation (π θ μ d x y : k) (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -d)
    (hc : y^2=quintic 1 π x 1) :
    (θ+μ^2*x)^5=(μ^5*y)^2-d := by
  have eq := affine_change 1 π θ μ d (by rwa [one_mul]) hm ht x
  rw [←hc] at eq
  linear_combination eq

/-- A point of the good model as an actual ideal class in the original coordinates. -/
def goodPoint (π θ μ d : k) [IsDedekindDomain (Cover d)]
    (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -d)
    (x y : k) (hc : y^2=quintic 1 π x 1) : ClassGroup (Cover d) :=
  pointIdealClass (θ+μ^2*x) (μ^5*y) (model_equation π θ μ d x y hp hm ht hc)

/-- Three input points on the good chart add to the conjugates of the two
remaining intersections, in the class group used by the exponent-17 descent. -/
theorem chart_addition [CharZero k] (dn : d≠0) (π θ μ : k) (hp : π^4=5)
    (hm : μ^2=θ*π) (ht : θ^5= -d) (hn : μ≠0)
    (a : Fin 5 → k) (inj : Function.Injective a) (v : k[X]) (deg : v.natDegree≤2)
    (on : ∀ i, (v.eval (a i))^2=quintic 1 π (a i) 1) :
    let pos := fun i => goodPoint π θ μ d hp hm ht (a i) (v.eval (a i)) (on i)
    let neg := fun i => goodPoint π θ μ d hp hm ht (a i) (-(v.eval (a i))) (by rw [neg_sq,on i])
    pos 0 * pos 1 * pos 2 = neg 3 * neg 4 := by
  intro pos neg
  let x := fun i => θ+μ^2*a i
  let L := oldPolynomial θ μ v
  have hx : Function.Injective x := by
    intro i j e
    exact inj (mul_left_cancel₀ (pow_ne_zero 2 hn) (add_left_cancel e))
  have curve (i) : (x i)^5=(L.eval (x i))^2-d := by
    rw [old_eval θ μ (a i) hn]
    exact model_equation π θ μ d (a i) _ hp hm ht (on i)
  have principal := quadratic_principal dn x hx L (old_degree _ _ _ deg) curve
  have e (i) : pointIdealClass (x i) (L.eval (x i)) (curve i)=pos i := by
    dsimp only [L,x,pos,goodPoint]
    congr 1
    exact old_eval _ _ _ hn _
  simp only [e] at principal
  have five : pos 0*pos 1*pos 2*pos 3*pos 4=1 := by
    simpa [Fin.prod_univ_succ,mul_assoc] using principal
  have pair (i) : pos i*neg i=1 := by
    simpa only [pos,neg,goodPoint,mul_neg] using point_pair dn (x i) (μ^5*v.eval (a i))
      (model_equation π θ μ d (a i) _ hp hm ht (on i))
  calc
    _ = (pos 0*pos 1*pos 2)*(pos 3*neg 3)*(pos 4*neg 4) := by rw [pair,pair,mul_one,mul_one]
    _ = (pos 0*pos 1*pos 2*pos 3*pos 4)*(neg 3*neg 4) := by ac_rfl
    _ = _ := by rw [five,one_mul]


section Octic

open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenGoodModelEmbedding
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The coefficient map on the fraction field of the octic completion. -/
@[no_expose] def fieldMap : Octic →+* ℂ_[5] := IsFractionRing.lift embedding_injective

theorem fieldMap_whole (t : R) : fieldMap (whole t)=embedding t :=
  IsFractionRing.lift_algebraMap _ _

def modelConstant : ℂ_[5] := embedding (curveConstant five)

theorem parameter_image : fieldMap parameter=modelConstant := fieldMap_whole _

theorem model_ne_zero : modelConstant≠0 := parameter_image ▸ (map_ne_zero fieldMap).mpr parameter_ne_zero

noncomputable instance cpCurveDedekind : IsDedekindDomain (Curve modelConstant) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr model_ne_zero)
noncomputable instance cpCoverDedekind : IsDedekindDomain (Cover modelConstant) := cover_dedekind model_ne_zero

abbrev ModelGroup := Additive (ClassGroup (Cover modelConstant))

/-- Change constants on the actual divisor group used in B258. -/
def toModel : OcticGroup →+ ModelGroup := (classMap fieldMap parameter_image).toAdditive

theorem toModel_injective : Function.Injective toModel := fun _ _ e =>
  Additive.toMul.injective (classMap_injective fieldMap parameter_image model_ne_zero (congrArg Additive.toMul e))

theorem toModel_point {t : R} (nz : t≠0) :
    toModel (point t) = Additive.ofMul (pointIdealClass (embedding origin+(embedding t)⁻¹^2)
      (embedding (SeventeenFiveCompletion.ordinate t)/(embedding t)^5)
      (d:=modelConstant) (by
        have h := congrArg fieldMap (on_curve nz)
        simpa only [SeventeenOcticJacobian.abscissa,SeventeenOcticJacobian.ordinate,map_pow,map_sub,map_add,map_inv₀,map_div₀,fieldMap_whole,
          parameter_image] using h)) := by
  classical
  apply (Additive.toMul (α:=ClassGroup (Cover modelConstant))).injective
  change classMap fieldMap parameter_image (if h : t=0 then 1 else _) = _
  rw [dite_eq_right nz]
  apply point_class_map fieldMap parameter_image _ _ (on_curve nz)
  · simp only [SeventeenOcticJacobian.abscissa,map_add,map_pow,map_inv₀,fieldMap_whole]
  · simp only [SeventeenOcticJacobian.ordinate,map_div₀,map_pow,fieldMap_whole]

theorem torsion_of_model {D : OcticGroup} (h : IsOfFinAddOrder (toModel D)) : IsOfFinAddOrder D := by
  obtain ⟨n,hn,e⟩ := h.exists_nsmul_eq_zero
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,toModel_injective (by rwa [map_nsmul,map_zero])⟩

end Octic
end
end Proofs.Beal.SeventeenChartClassAddition
