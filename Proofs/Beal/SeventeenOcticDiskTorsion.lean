module

public import Proofs.Beal.SeventeenGoodDiskPoints
public import Proofs.Beal.SeventeenDiskRelations
import Mathlib.Tactic

/-! # Vanishing integrals of an actual octic divisor sum force torsion -/

@[expose] public section
namespace Proofs.Beal.SeventeenOcticDiskTorsion

open PowerSeries SeventeenGoodDiskPoints SeventeenGoodDiskTorsion SeventeenIntegratedAddition
open SeventeenEvaluatedAddition SeventeenOrdinaryPrimitives SeventeenSignedGoodPoint
open SeventeenGoodModelEmbedding SeventeenChartClassAddition SeventeenDiskEvaluation
open SeventeenAbelDiskPullback SeventeenDiskRelations SeventeenDiskPrimitives
open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticJacobian
open SeventeenReductionCharts SeventeenCurveDescent SeventeenOcticPrimitives

noncomputable section
attribute [local instance] SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs

private theorem split_sums {A B C : Type*} [Zero A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : A → C) (fz : f 0=0) (gz : g 0=0) (z : FreeAbelianGroup A) :
    ∃ l r : List A, (∀ a∈l++r, a≠0) ∧
      FreeAbelianGroup.lift f z=(l.map f).sum-(r.map f).sum ∧
      FreeAbelianGroup.lift g z=(l.map g).sum-(r.map g).sum := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨[],[],by simp⟩
  | of a =>
    by_cases h : a=0
    · exact ⟨[],[],by simp [h,fz,gz]⟩
    · exact ⟨[a],[],by simp [h]⟩
  | neg a ih =>
    obtain ⟨l,r,nz,hf,hg⟩ := ih
    refine ⟨r,l,?_,by rw [map_neg,hf,neg_sub],by rw [map_neg,hg,neg_sub]⟩
    simpa only [List.forall_mem_append, and_comm] using nz
  | add x y hx hy =>
    obtain ⟨l,r,n₁,f₁,g₁⟩ := hx
    obtain ⟨s,t,n₂,f₂,g₂⟩ := hy
    refine ⟨l++s,r++t,?_,?_,?_⟩
    · simp only [List.forall_mem_append] at *
      exact ⟨⟨n₁.1,n₂.1⟩,n₁.2,n₂.2⟩
    · simp only [map_add,f₁,f₂,List.map_append,List.sum_append]
      abel
    · simp only [map_add,g₁,g₂,List.map_append,List.sum_append]
      abel

/-- The two scalar changes of differentials act additively on all sums. -/
private def changeReadings {A K : Type*} [CommRing A] [Field K] (i : A →+* K) (μ δ : K) :
    A × A →+ K × K where
  toFun u := (μ^3*i u.1,μ*(i u.2+δ*i u.1))
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp <;> ring

private theorem mapped_sum {A B C : Type*} [AddCommMonoid B] [AddCommMonoid C]
    (h : B →+ C) (f : A → B) (g : A → C) (eq : ∀ a, h (f a)=g a) (l : List A) :
    h (l.map f).sum=(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,map_add,eq,ih]

private theorem balance {K : Type*} [NormedField K] [CharZero K]
    (i : R →+* K) (π θ μ : K) (data : DiskIntegrals i π θ μ)
    (S G : R⟦X⟧) (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0)
    (h0 : constantCoeff S=1) (inv : S*G=1) (sq : S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10)
    (l r : List R) (eq : (l.map (fun t => (D.value 0 t,I.value 0 t))).sum=
      (r.map (fun t => (D.value 0 t,I.value 0 t))).sum) :
    let v := fun t => seriesValue (chartParameter μ (i origin-θ)) (i t)
    let g := fun t => (goodValue π 2 (v t),goodValue π 0 (v t))
    (l.map g).sum=(r.map g).sum := by
  intro v g
  let f := fun t => (D.value 0 t,I.value 0 t)
  let h := changeReadings i μ (i origin-θ)
  have e (t) : h (f t)=g t := by
    obtain ⟨_,_,e₁,e₂⟩ := data S G D I h0 inv sq t
    apply Prod.ext e₁.tsum_eq.symm
    change μ*(i (I.value 0 t)+(i origin-θ)*i (D.value 0 t))=goodValue π 0 (v t)
    rw [goodValue,pow_zero,one_mul]
    exact e₂.tsum_eq.symm
  exact (mapped_sum h f g e l).symm.trans ((congrArg h eq).trans (mapped_sum h f g e r))

/-- Use the signed affine representatives at every original nonzero parameter. -/
private theorem octic_at {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K]
    (i : R →+* K) {p : IntRing K} {d : K} [IsDedekindDomain (Cover d)] [IsDedekindDomain (Curve d)]
    (M : Model p d) (dn : d≠0) (F : Frame p) (H : InfinityBranch p)
    (inject : Set.InjOn (chart F.q₁ F.q₂ F.first.density F.second.density)
      {u : K × K | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4}) (fiveSmall : ‖(5:K)‖<1)
    (lift : OcticGroup →+ Additive (ClassGroup (Cover d)))
    (reflect : ∀ {P}, IsOfFinAddOrder (lift P) → IsOfFinAddOrder P)
    (signed : ∀ t : R, t≠0 →
      let s := seriesValue (chartParameter M.μ (i origin-M.θ)) (i t)
      let B := goodReciprocal 1 (inc p)
      let b := seriesValue B s
      s≠0 ∧ ‖s‖<1 ∧ ‖b-1‖<1 ∧ HasSum (fun n => coeff n B*s^n) b ∧
      ∃ hc, lift (point t)=M.point (s⁻¹^2) (s^5*b)⁻¹ hc)
    (data : DiskIntegrals i (inc p) M.θ M.μ) : ZeroIntegralsTorsion := by
  intro S G D I h0 inv sq z hz
  let f := fun t => (D.value 0 t,I.value 0 t)
  have fz : f 0=0 := by simp [f,IntegratedDifferential.value]
  have pz : point 0=0 := by simp [point]
  obtain ⟨l,r,nz,divs,intg⟩ := split_sums point f pz fz z
  have eq : (l.map f).sum=(r.map f).sum := sub_eq_zero.mp (intg.symm.trans hz)
  let v := fun t => seriesValue (chartParameter M.μ (i origin-M.θ)) (i t)
  let tag := fun t => lift (point t)
  have tors := points_torsion M dn H inject fiveSmall l r v tag (by
    intro a ha
    obtain ⟨ne,small,_,_,hc,val⟩ := signed a (nz a ha)
    exact ⟨ne,small,hc,val⟩) (balance i (inc p) M.θ M.μ data S G D I h0 inv sq l r eq)
  apply reflect
  change IsOfFinAddOrder (lift (FreeAbelianGroup.lift point z))
  rw [divs,map_sub,mapped_sum lift point tag (fun _ => rfl) l,
    mapped_sum lift point tag (fun _ => rfl) r]
  exact tors

private theorem of_models {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [NormedAlgebra ℚ_[5] K] [CompleteSpace K] [IsAlgClosed K]
    (i : R →+* K) {d : K} [IsDedekindDomain (Cover d)] [IsDedekindDomain (Curve d)]
    (dn : d≠0) (lift : OcticGroup →+ Additive (ClassGroup (Cover d)))
    (reflect : ∀ {P}, IsOfFinAddOrder (lift P) → IsOfFinAddOrder P)
    (N : K → ℝ) (norm_spec : ∀ x, N x=‖x‖)
    (two : N ((2:K))=1) (fiveSmall : N ((5:K))<1)
    (params : ∃ π θ μ : K, π^4=5 ∧ θ^5= -d ∧ μ^2=θ*π ∧
      N (π)<1 ∧ N (θ)=1 ∧ μ≠0 ∧ N (μ)<1 ∧ N (i origin-θ)<1)
    (branches : ∀ p : IntRing K, N (inc p)<1 →
      ∃ y z : IntRing K, ∃ B : Branch p 2 y, ∃ D : Branch p 3 z,
        Set.InjOn (chart 2 3 B.density D.density) {u : K × K | N (u.1)≤1/4 ∧ N (u.2)≤1/4})
    (affine : ∀ π θ μ : K, ∀ (hp : π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -d),
      μ≠0 → N (π)<1 → N (μ)<1 → N (i origin-θ)<1 → ∀ t : R, t≠0 →
      let s := seriesValue (chartParameter μ (i origin-θ)) (i t)
      let B := goodReciprocal 1 π
      let b := seriesValue B s
      s≠0 ∧ N (s)<1 ∧ N (b-1)<1 ∧ HasSum (fun n => coeff n B*s^n) b ∧
      ∃ hc, lift (point t)=Additive.ofMul (goodPoint π θ μ d hp hm ht (s⁻¹^2) (s^5*b)⁻¹ hc))
    (hd : d=i (curveConstant five)) (ci : Continuous i) (ib : ∀ x, N (i x)≤1) : ZeroIntegralsTorsion := by
  simp only [norm_spec] at two fiveSmall params branches affine ib
  obtain ⟨π,θ,μ,hp,ht,hm,pp,_,mn,m1,δ1⟩ := params
  let p : IntRing K := ⟨π,pp.le⟩
  let M : Model p d := ⟨θ,μ,hp,hm,ht,mn⟩
  obtain ⟨F,H,inject⟩ := frame_of_branches p two (branches p pp)
  exact octic_at i M dn F H inject fiveSmall lift reflect (affine π θ μ hp hm ht mn pp m1 δ1)
    (integrals_at i ci ib π θ μ hp hm (ht.trans (congrArg Neg.neg hd)) pp m1 δ1)

/-- The ordinary chart proposition, with the primality instance explicit.
Transport it once, before instantiating the valuation ring throughout it. -/
private def OrdinaryAt (prime : Fact (Nat.Prime 5)) : Prop :=
  letI := prime
  ∀ p : IntRing ℂ_[5], ‖inc p‖<1 →
    ∃ y z : IntRing ℂ_[5], ∃ B : Branch p 2 y, ∃ D : Branch p 3 z,
      Set.InjOn (chart 2 3 B.density D.density) {u : ℂ_[5] × ℂ_[5] | ‖u.1‖≤1/4 ∧ ‖u.2‖≤1/4}

private theorem ordinary_at (prime : Fact (Nat.Prime 5)) : OrdinaryAt prime := by
  have old : OrdinaryAt SeventeenOrdinaryPrimitives.instFactPrimeOfNatNat_proofs := ordinary_disks
  exact (congrArg OrdinaryAt (Subsingleton.elim _ prime)).mp old

theorem local_torsion : ZeroIntegralsTorsion := by
  apply of_models embedding (d:=modelConstant) (lift:=toModel)
      (N:=fun x : ℂ_[5] => ‖x‖)
  · as_aux_lemma => exact model_ne_zero
  · as_aux_lemma => exact torsion_of_model
  · as_aux_lemma => intro x; rfl
  · as_aux_lemma =>
      rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 2,norm_algebraMap']
      exact (Padic.norm_natCast_eq_one_iff (p:=5) (n:=2)).mpr (by decide)
  · as_aux_lemma =>
      rw [←map_ofNat (algebraMap ℚ_[5] ℂ_[5]) 5,norm_algebraMap']
      have h : ‖(5:ℚ_[5])‖=(5:ℝ)⁻¹ := Padic.norm_p (p:=5)
      rw [h]
      norm_num
  · as_aux_lemma => exact parameters
  · as_aux_lemma => exact ordinary_at SeventeenGoodModelEmbedding.instFactPrimeOfNatNat_proofs
  · as_aux_lemma => exact octic_signed_points
  · as_aux_lemma => rfl
  · as_aux_lemma => exact embedding_continuous
  · as_aux_lemma => exact bounded

/-- The only remaining arithmetic hypothesis for this integer branch. -/
theorem ramified_excluded (classes : SeventeenClassCriterion.NoInvertedFiveTorsion)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (ram : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) : a^17+b^17≠c^5 :=
  ramified_odd_excluded local_torsion classes nz prim ram odd

end
end Proofs.Beal.SeventeenOcticDiskTorsion
