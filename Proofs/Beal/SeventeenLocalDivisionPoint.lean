module

public import Proofs.Beal.SeventeenLocalFifthRoot
public import Proofs.Beal.SeventeenLocalInterpolation

/-! # Local division with the signed sample character at exponent seventeen -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalDivisionPoint

open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticPrimitives
open SeventeenOcticSamples SeventeenLocalFifthRoot SeventeenDiskPrimitives
open PowerSeries Filter
open scoped Topology PowerSeries

noncomputable section

abbrev E := CyclotomicField 5 H
def fifthPowers := (powMonoidHom 5 : Eˣ →* Eˣ).range
abbrev Classes := Additive (Eˣ ⧸ fifthPowers)

def embedUnits : Aˣ →* Eˣ :=
  Units.map ((algebraMap H E).comp (algebraMap A H)).toMonoidHom

def unitAt (e : ℤ) (i : ℕ) : Aˣ :=
  (unit_factor (sample traceLift i) e).unit

private def totalUnit (e : ℤ) := ∏ i : Fin 16, unitAt e i ^ weight i

private theorem total_value (e : ℤ) : (totalUnit e : A) = productAt e := by
  unfold totalUnit productAt
  rw [Units.coe_prod, ← List.prod_ofFn]
  rfl

def signedClassMap := (QuotientGroup.mk' fifthPowers).comp embedUnits

/-- The class of the signed branch ratio at the specified sample. -/
def sampleClass (i : Fin 16) : Classes :=
  Additive.ofMul (signedClassMap (unitAt (-1) i / unitAt 1 i))

theorem exponent (x : Classes) : (5 : ℕ) • x = 0 := by
  apply Additive.toMul.injective
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective fifthPowers x.toMul
  simp only [toMul_nsmul,toMul_zero,←hu,←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

/-- A nonzero prime-field multiple of the weighted sum is nonzero in the field units modulo fifth powers. -/
theorem weighted_nonzero (s : ℕ) (hs : ¬5 ∣ s) :
    s • (∑ i : Fin 16, weight i • sampleClass i) ≠ 0 := by
  intro h
  have he := congrArg Additive.toMul h
  simp only [toMul_nsmul,toMul_sum,sampleClass,toMul_ofMul,toMul_zero,←map_pow,←map_prod,
    div_pow,Finset.prod_div_distrib] at he
  rw [← div_pow] at he
  change (QuotientGroup.mk' fifthPowers) (embedUnits ((totalUnit (-1)/totalUnit 1)^s))=1 at he
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp he
  change y^5=embedUnits ((totalUnit (-1)/totalUnit 1)^s) at hy
  have value (u : Aˣ) : (embedUnits u : E)=algebraMap H E (algebraMap A H (u:A)) := rfl
  have hv := congrArg (fun x : Eˣ => (x:E)) hy.symm
  simp only [map_pow,map_div,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,value,total_value] at hv
  apply cyclotomic_obstruction s hs
  exact ⟨(y:E),by simpa only [ratio,map_div₀] using hv⟩

private theorem vanish (err : ℕ → R) :
    Tendsto (fun n => (5^n : ℕ) • err n) atTop (𝓝 0) := by
  apply maximalIdeal.hasBasis_nhds_zero_adic.tendsto_right_iff.mpr
  intro k _
  filter_upwards [eventually_ge_atTop k] with n hn
  change _ ∈ maximalIdeal^k
  rw [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_dvd_pow _ hn).trans (dvd_mul_right _ _)

variable {J W : Type*} [AddCommGroup J] [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup W] [TopologicalSpace W] [T2Space W]

/-- Every integral coordinate pair lies in the logarithm image if the sixteen
specified samples have these coordinates. The coefficients can vary freely
with the precision since the image is compact. -/
theorem integral_in_image (logarithm : J →+ W) (cont : Continuous logarithm)
    (chart : R × R →+ W) (cc : Continuous chart)
    (v : Fin 16 → R × R) (hv : ∀ i, reducePair (v i)=columnPair i)
    (pts : Fin 16 → J) (columns : ∀ i, logarithm (pts i)=chart (v i)) (target : R × R) :
    ∃ P : J, logarithm P=chart target := by
  choose c err hc using approximate v hv target
  have hz : Tendsto (fun n => (5^n:ℕ) • err n) atTop (𝓝 0) :=
    (vanish (fun n => (err n).1)).prodMk_nhds (vanish (fun n => (err n).2))
  have lim : Tendsto (fun n => ∑ i, c n i • v i) atTop (𝓝 target) := by
    have eq (n : ℕ) : (∑ i, c n i • v i)=target-(5^n:ℕ) • err n := by rw [hc n]; abel
    simpa only [eq,sub_zero] using
      (show Tendsto (fun n => target-(5^n:ℕ) • err n) atTop (𝓝 (target-0)) from
        tendsto_const_nhds.sub hz)
  apply (isCompact_range cont).isClosed.mem_of_tendsto (cc.continuousAt.tendsto.comp lim)
  apply Eventually.of_forall
  intro n
  exact ⟨∑ i, c n i • pts i,by simp only [Function.comp_apply,map_sum,map_nsmul,columns]⟩

private theorem divide_pair (x : R × R) (h : reducePair x=0) : ∃ y : R × R, x=(5:ℕ) • y := by
  obtain ⟨a,ha⟩ := (residue_zero_iff x.1).mp (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := (residue_zero_iff x.2).mp (congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext (by simpa [nsmul_eq_mul] using ha) (by simpa [nsmul_eq_mul] using hb)⟩

private theorem weighted_columns : (∑ i : Fin 16, weight i • columnPair i)=(0,1) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [nsmul_eq_mul]
    rw [←List.sum_ofFn]
    exact sample_residues.1
  · rw [Prod.snd_sum]
    simp only [nsmul_eq_mul]
    rw [←List.sum_ofFn]
    exact sample_residues.2

/-- Match the target logarithm while keeping its prescribed fifth-power class. -/
theorem exact_sample_lift (logarithm : J →+ W) (cont : Continuous logarithm)
    (chart : R × R →+ W) (cc : Continuous chart) (character : J →+ Classes)
    (v : Fin 16 → R × R) (hv : ∀ i, reducePair (v i)=columnPair i)
    (pts : Fin 16 → J) (columns : ∀ i, logarithm (pts i)=chart (v i))
    (classes : ∀ i, character (pts i)=sampleClass i) (target : R × R)
    (s : ℕ) (hs : ¬5 ∣ s) (direction : reducePair target=(0,(s:κ five))) :
    ∃ Q : J, logarithm Q=chart target ∧ character Q≠0 := by
  let base := s • ∑ i : Fin 16, weight i • v i
  have red : reducePair (target-base)=0 := by
    rw [map_sub,sub_eq_zero,direction]
    simp only [base,map_nsmul,map_sum,hv,weighted_columns]
    exact Prod.ext (smul_zero s).symm (by change _=s • (1:κ five); rw [nsmul_eq_mul,mul_one])
  obtain ⟨err,he⟩ := divide_pair _ red
  have target_eq : target=base+(5:ℕ) • err := by rw [←he]; abel
  obtain ⟨P,hP⟩ := integral_in_image logarithm cont chart cc v hv pts columns err
  refine ⟨s • (∑ i : Fin 16, weight i • pts i)+(5:ℕ) • P,?_,?_⟩
  · rw [target_eq]
    simp only [base,map_add,map_nsmul,map_sum,hP,columns]
  · simp only [map_add,map_nsmul,map_sum,classes,exponent]
    intro h
    exact weighted_nonzero s hs ((_root_.add_zero (s • ∑ i : Fin 16, weight i • sampleClass i)).symm.trans h)

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A primitive integer solution in the odd, ramified branch forces an exact
local division point of nonzero signed class whenever the proposed local
Jacobian, logarithm coordinates, and descent character realize these data. -/
theorem of_integer_solution {a b c : ℤ} (nonzero : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) :
    ∃ (S G : R⟦X⟧) (D : IntegratedDifferential G 2) (L : IntegratedDifferential G 0)
      (u n : ℤ) (m : ℕ) (w : Integers) (p : SignedParameter five origin a b u w),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      a+b=17^4*u^5 ∧ u=5^m*n ∧ 0<m ∧ ¬(5:ℤ) ∣ n ∧
      let T := (u:R)*(p.unit:R)
      ordinate T=16*((a:R)-b)*(p.unit:R)^5 ∧
      ∀ (point : R → J) (logarithm : J →+ W) (chart : R × R →+ W) (character : J →+ Classes),
        Continuous logarithm → Continuous chart →
        Function.Injective (fun P : J => (5:ℕ) • P) →
        (∀ P, logarithm P=0 → IsOfFinAddOrder P) →
        (∀ t, logarithm (point t)=chart (D.value 0 t,L.value 0 t)) →
        (∀ i : Fin 16, character (point (sample traceLift i))=sampleClass i) →
        ∃ Q : J, (5^m:ℕ) • Q=point T ∧ character Q≠0 := by
  obtain ⟨S,G,D,L,h0,hinv,hsq,samples,u,n,m,w,p,hu,hm,hn,hn5,_,hord,hD,hL,hDr,hLr,hNZ⟩ :=
    solution_and_samples nonzero prim eqn h17 odd
  refine ⟨S,G,D,L,u,n,m,w,p,h0,hinv,hsq,hu,hn,hm,hn5,hord,?_⟩
  intro point logarithm chart character cont cc inject kernel coords classes
  let V := (n:R)*(p.unit:R)
  let target : R × R := (D.value m V,L.value m V)
  let v (i : Fin 16) : R × R := (D.value 0 (sample traceLift i),L.value 0 (sample traceLift i))
  let s := (tangentScalar a n).val
  have cast_s : (s : κ five)=ZMod.castHom (dvd_refl 5) (κ five) (tangentScalar a n) := by
    calc
      _ = ZMod.castHom (dvd_refl 5) (κ five) (s:ZMod 5) :=
        (map_natCast (ZMod.castHom (dvd_refl 5) (κ five)) s).symm
      _ = _ := by rw [show (s:ZMod 5)=tangentScalar a n from ZMod.natCast_zmod_val _]
  have hs : ¬5 ∣ s := fun h => hNZ (cast_s.symm.trans ((CharP.cast_eq_zero_iff _ 5 s).mpr h))
  have direction : reducePair target=(0,(s:κ five)) :=
    Prod.ext hDr (hLr.trans cast_s.symm)
  have hv (i : Fin 16) : reducePair (v i)=columnPair i :=
    Prod.ext (samples (sample traceLift i)).1 (samples (sample traceLift i)).2
  obtain ⟨P,hP,hclass⟩ := exact_sample_lift logarithm cont chart cc character v hv
    (fun i => point (sample traceLift i)) (fun i => coords _) classes target s hs direction
  have pair_eq : (D.value 0 ((u:R)*(p.unit:R)),L.value 0 ((u:R)*(p.unit:R)))=(5^m:ℕ) • target := by
    apply Prod.ext
    · change _=(5^m:ℕ) • D.value m V
      simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hD.symm
    · change _=(5^m:ℕ) • L.value m V
      simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hL.symm
  have div_log : logarithm (point ((u:R)*(p.unit:R)))=(5^m:ℕ) • logarithm P := by
    rw [coords,pair_eq,map_nsmul,hP]
  obtain ⟨Q,hQ,e⟩ := SeventeenLocalInterpolation.exact_root (L:=J) (W:=W) (V:=Classes) logarithm character exponent
    inject kernel _ P m div_log
  exact ⟨Q,hQ,e ▸ hclass⟩

end
end Proofs.Beal.SeventeenLocalDivisionPoint
