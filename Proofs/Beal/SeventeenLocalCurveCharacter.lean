module

public import Proofs.Beal.SeventeenLocalDivisionPoint
public import Proofs.Beal.SeventeenKummerEvaluation

/-! # The ordinary descent value on the conductor-17 disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalCurveCharacter

open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenTraceField
open SeventeenLocalFifthRoot SeventeenLocalDivisionPoint SeventeenOcticSamples
open Polynomial

noncomputable section

abbrev U := SeventeenLocalDivisionPoint.E

def toField : A →+* U := (algebraMap H U).comp (algebraMap A H)
def diskMap : R →+* U := toField.comp inclusion

theorem inclusion_of (r : Integers) : inclusion (ι five r)=algebraMap _ A
    (algebraMap Integers SeventeenSampleCharacter.O17 r) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ _ n (inclusion (AdicCompletion.of five Integers r))=
    AdicCompletion.evalₐ _ n (AdicCompletion.of p _ _)
  rw [inclusion,AdicCompletion.evalₐ_liftRingHom,AdicCompletion.evalₐ_of]
  change level n (AdicCompletion.evalₐ five n (AdicCompletion.of five Integers r))=_
  rw [AdicCompletion.evalₐ_of,level,Ideal.Quotient.lift_mk]
  rfl
  case hf => intro m n h; exact compatible h

private theorem residue_kernel {v : R} (hz : inclusion v=0) : residue v=0 := by
  have e := congrArg (AdicCompletion.evalₐ p 1) hz
  rw [inclusion,AdicCompletion.evalₐ_liftRingHom,map_zero] at e
  change level 1 ((AdicCompletion.evalₐ five 1) v)=0 at e
  let lift := (Ideal.quotEquivOfEq (pow_one five)).symm.toRingHom
  change _=0
  let : Field (κ five) := Ideal.Quotient.field five
  have : (p^1).IsMaximal := by rw [pow_one]; infer_instance
  have embed : Function.Injective ((level 1).comp lift) := RingHom.injective _
  apply embed
  rw [map_zero]
  convert e using 1
  change level 1 (lift (AdicCompletion.evalOneₐ five v))=_
  congr 1
  exact (Ideal.quotEquivOfEq (pow_one five)).symm_apply_apply _
  case hf => intro m n h; exact compatible h

theorem inclusion_injective : Function.Injective inclusion := by
  apply (injective_iff_map_eq_zero inclusion).mpr
  intro x hx
  have all (n : ℕ) : ∀ y : R, inclusion y=0 → (5:R)^n ∣ y := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      obtain ⟨q,hq⟩ := (residue_zero_iff y).mp (residue_kernel hy)
      have hq0 : inclusion q=0 := by
        rw [hq,map_mul,map_ofNat] at hy
        exact (mul_eq_zero.mp hy).resolve_left (by norm_num)
      obtain ⟨t,ht⟩ := ih q hq0
      exact ⟨t,by rw [hq,ht,pow_succ']; ring⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y,hy⟩ := all n x hx
  have zero : (5:Integers ⧸ five^n)^n=0 := by
    change (Ideal.Quotient.mk _ (5:Integers))^n=0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,five,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  rw [hy,map_mul,map_pow,map_ofNat,zero,zero_mul,map_zero]

theorem diskMap_injective : Function.Injective diskMap :=
  (algebraMap H U).injective.comp ((IsFractionRing.injective A H).comp inclusion_injective)

theorem branch_square : B^2=inclusion (curveConstant five) := by
  have root : rootInt^2=algebraMap Integers SeventeenSampleCharacter.O17 integralTrace*rootInt-1 := by
    apply NumberField.RingOfIntegers.ext
    change zeta^2=(zeta+zeta⁻¹)*zeta-1
    rw [add_mul,inv_mul_cancel₀ (primitive.ne_zero (by decide))]
    ring
  have quad : z17^2=inclusion traceLift*z17-1 := by
    rw [traceLift,inclusion_of]
    simpa only [z17,map_pow,map_mul,map_sub,map_one] using congrArg (algebraMap _ A) root
  have d := congrArg inclusion (constant_eq five)
  change inclusion ((2-traceLift)*curveConstant five)=inclusion (-(2^8*17^8*(2+traceLift))) at d
  simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat] at d
  have left : (1-z17)^2= -z17*(2-inclusion traceLift) := by linear_combination quad
  have right : (1+z17)^2=z17*(2+inclusion traceLift) := by linear_combination quad
  apply (one_minus_unit.pow 2).mul_left_cancel
  calc
    (1-z17)^2*B^2 = ((1-z17)*B)^2 := (mul_pow ..).symm
    _ = (16*17^4:A)^2*(1+z17)^2 := by rw [branch_identity,mul_pow]
    _ = (1-z17)^2*inclusion (curveConstant five) := by
      rw [left,right]
      linear_combination z17*d

def xCoord (T : R) : U := diskMap origin + (diskMap T)⁻¹^2
def yCoord (T : R) : U := diskMap (ordinate T)/(diskMap T)^5

def factor (e : ℤ) (T : R) : Uˣ := embedUnits (unit_factor T e).unit

theorem factor_value (e : ℤ) (T : R) :
    (factor e T : U)=diskMap (ordinate T)+(e:U)*toField B*(diskMap T)^5 := by
  change toField (↑(unit_factor T e).unit:A)=_
  rw [IsUnit.unit_spec,map_add,map_mul,map_mul,map_pow,map_intCast]
  rfl

theorem factors_product (T : R) :
    (factor (-1) T : U)*(factor 1 T : U)=(1+diskMap origin*(diskMap T)^2)^5 := by
  have sq := congrArg diskMap (ordinate_spec T).1
  simp only [radicand,map_add,map_one,map_mul,map_pow] at sq
  have b : (toField B)^2=diskMap (curveConstant five) := by rw [←map_pow,branch_square]; rfl
  simp only [factor_value,Int.cast_neg,Int.cast_one,neg_one_mul,one_mul]
  linear_combination sq-(diskMap T)^10*b

private theorem nz {T : R} (h : T≠0) : diskMap T≠0 :=
  fun e => h (diskMap_injective (e.trans (map_zero diskMap).symm))

theorem affine_factors {T : R} (h : T≠0) (e : ℤ) :
    (factor e T : U)=(diskMap T)^5*(yCoord T+(e:U)*toField B) := by
  rw [factor_value,yCoord]
  field_simp [nz h]

theorem affine_curve {T : R} (h : T≠0) :
    yCoord T^2=xCoord T^5+(toField B)^2 ∧ xCoord T≠0 ∧
    yCoord T-toField B≠0 ∧ yCoord T+toField B≠0 := by
  have H := congrArg diskMap (ordinate_spec T).1
  simp only [radicand,map_add,map_one,map_mul,map_pow] at H
  have b : (toField B)^2=diskMap (curveConstant five) := by rw [←map_pow,branch_square]; rfl
  have ym : yCoord T-toField B≠0 := by
    have e := affine_factors h (-1)
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] at e
    exact right_ne_zero_of_mul (e ▸ (factor (-1) T).ne_zero)
  have yp : yCoord T+toField B≠0 := by
    have e := affine_factors h 1
    simp only [Int.cast_one,one_mul] at e
    exact right_ne_zero_of_mul (e ▸ (factor 1 T).ne_zero)
  have he : yCoord T^2=xCoord T^5+(toField B)^2 := by
    rw [yCoord,xCoord,b]
    field_simp [nz h]
    linear_combination H
  refine ⟨he,?_,ym,yp⟩
  intro hx
  rw [hx,zero_pow (by decide : 5≠0),zero_add] at he
  exact (mul_ne_zero ym yp) (by linear_combination he)

/-- Mumford representatives for the disk image. The center represents infinity
relative to itself. All other parameters give a single affine divisor. -/
def mumford (T : R) : U[X] × U[X] := by
  classical
  exact if T=0 then (1,0) else (X-C (xCoord T),C (yCoord T))

private theorem center : mumford 0=(1,0) := by classical simp [mumford]
private theorem off_center {T : R} (h : T≠0) :
    mumford T=(X-C (xCoord T),C (yCoord T)) := by classical simp [mumford,h]

theorem admissible (T : R) : (mumford T).1.Monic ∧ (mumford T).1.natDegree≤1 ∧
    (mumford T).1 ∣ X^5+C ((toField B)^2)-(mumford T).2^2 := by
  classical
  by_cases h : T=0
  · subst T; simp [center]
  · rw [off_center h]
    refine ⟨monic_X_sub_C _,by simp,?_⟩
    apply dvd_iff_isRoot.mpr
    simpa [IsRoot.def] using sub_eq_zero.mpr (affine_curve h).1.symm

def evaluation (T : R) : U :=
  SeventeenKummerEvaluation.value (mumford T).1 (mumford T).2 (toField B)

theorem evaluation_at_center : evaluation 0=1 := by
  simp [evaluation,center,SeventeenKummerEvaluation.value]

theorem evaluation_off_center {T : R} (h : T≠0) : evaluation T=yCoord T-toField B := by
  simp [evaluation,off_center h,SeventeenKummerEvaluation.value,←map_sub]

theorem evaluation_ne_zero (T : R) : evaluation T≠0 := by
  by_cases h : T=0
  · subst T; rw [evaluation_at_center]; exact one_ne_zero
  · rw [evaluation_off_center h]; exact (affine_curve h).2.2.1

def ordinaryClass (T : R) : Classes :=
  Additive.ofMul ((QuotientGroup.mk' fifthPowers) (Units.mk0 (evaluation T) (evaluation_ne_zero T)))

abbrev unitClass (u : Uˣ) : Classes :=
  Additive.ofMul ((QuotientGroup.mk' fifthPowers) u)

private theorem class_mul (u v : Uˣ) :
    unitClass (u*v)=unitClass u+unitClass v := by simp only [unitClass,map_mul,ofMul_mul]

private theorem class_pow_five (u : Uˣ) : unitClass (u^5)=0 :=
  by
    apply Additive.toMul.injective
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

private theorem ordinate_zero : ordinate 0=1 := by
  apply (unique_ordinate 0).unique (ordinate_spec 0)
  simp [radicand]

theorem single_factor (T : R) : unitClass (factor (-1) T)=ordinaryClass T := by
  by_cases h : T=0
  · subst T
    have e : factor (-1) 0=1 := Units.ext (by simp [factor_value,ordinate_zero])
    simp [e,unitClass,ordinaryClass,evaluation_at_center]
  · let t := Units.mk0 (diskMap T) (nz h)
    let y := Units.mk0 (evaluation T) (evaluation_ne_zero T)
    have eq : factor (-1) T=t^5*y := by
      apply Units.ext
      simpa only [t,y,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,evaluation_off_center h,
        Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] using affine_factors h (-1)
    rw [eq,class_mul,class_pow_five]
    exact _root_.zero_add (unitClass y)

/-- The signed sample is twice the ordinary single-factor class from the
degree-one resultant. This uses the actual field and both exact curve coordinates. -/
theorem signed_is_double (i : Fin 16) : sampleClass i=2 • ordinaryClass (sample traceLift i) := by
  let T := sample traceLift i
  let a := factor (-1) T
  let b := factor 1 T
  have n0 : 1+diskMap origin*(diskMap T)^2≠0 := by
    intro h
    have p := factors_product T
    rw [h,zero_pow (by decide : 5≠0)] at p
    exact (mul_ne_zero a.ne_zero b.ne_zero) p
  let x := Units.mk0 _ n0
  have eq : a*b=x^5 := Units.ext (factors_product T)
  have ab : unitClass a+unitClass b=0 := by rw [←class_mul,eq,class_pow_five]
  have diff : sampleClass i=unitClass a-unitClass b := by
    change Additive.ofMul ((QuotientGroup.mk' fifthPowers) (embedUnits
      (unitAt (-1) i/unitAt 1 i)))=_
    simp only [_root_.map_div,ofMul_div,unitClass]
    rfl
  rw [diff,←single_factor T]
  change unitClass a-unitClass b=2 • unitClass a
  have twice {V : Type} [AddCommGroup V] (c d : V) (z : c+d=0) : c-d=2 • c := by
    rw [two_nsmul]
    linear_combination (norm := abel) -z
  exact twice (V:=Classes) (unitClass a) (unitClass b) ab

/-- The weighted ordinary divisor evaluations are already nonzero without
assuming any group of Jacobian points or a logarithm. -/
theorem ordinary_weighted_nonzero (s : ℕ) (hs : ¬5 ∣ s) :
    s • (∑ i : Fin 16, weight i • ordinaryClass (sample traceLift i))≠0 := by
  intro h
  apply weighted_nonzero s hs
  have twice_sum {V : Type} [AddCommGroup V] (a : Fin 16 → V) :
      s • (∑ i : Fin 16, weight i • ((2:ℕ) • a i))=(2:ℕ) • (s • ∑ i : Fin 16, weight i • a i) := by
    rw [smul_comm 2 s]
    apply congrArg (fun x : V => s • x)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun (i : Fin 16) _ => smul_comm (weight i) (2:ℕ) (a i))
  calc
    _ = (2:ℕ) • (s • ∑ i : Fin 16, weight i • ordinaryClass (sample traceLift i)) := by
      simpa only [signed_is_double] using twice_sum (V:=Classes) (fun i => ordinaryClass (sample traceLift i))
    _ = 0 := by rw [h]; exact nsmul_zero (M:=Classes) 2

/-- In the local descent field the disk recovers the affine coordinates
of the point obtained by the global ramified factorization. -/
theorem integer_coordinates {a b u : ℤ} {w : Integers}
    (p : SignedParameter five origin a b u w) (hu : u≠0)
    (ordinate_eq : ordinate ((u:R)*(p.unit:R))=16*((a:R)-b)*(p.unit:R)^5) :
    let T := (u:R)*(p.unit:R)
    xCoord T=4*diskMap (ι five w)/(u:U)^2 ∧ yCoord T=16*((a:U)-b)/(u:U)^5 := by
  dsimp only
  have u0 : (u:U)≠0 := by exact_mod_cast hu
  have v0 := (p.unit.isUnit.map diskMap).ne_zero
  have h := congrArg diskMap p.square
  simp only [map_mul,map_sub,map_pow,map_intCast,map_ofNat,map_one] at h
  constructor
  · rw [xCoord,map_mul,map_intCast]
    field_simp [u0,v0]
    linear_combination -h
  · rw [yCoord,ordinate_eq]
    simp only [map_mul,map_sub,map_pow,map_intCast,map_ofNat,mul_pow]
    field_simp [u0,v0]

open SeventeenDiskPrimitives SeventeenOcticPrimitives
open scoped PowerSeries

/-- Under the usual logarithm and ordinary divisor-evaluation laws, the
integer point has a local 5ᵐ-division point with nonzero ordinary Kummer class. -/
theorem ordinary_division {J W : Type*} [AddCommGroup J] [TopologicalSpace J] [CompactSpace J]
    [AddCommGroup W] [TopologicalSpace W] [T2Space W] {a b c : ℤ} (nonzero : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) :
    ∃ (S G : R⟦X⟧) (D : IntegratedDifferential G 2) (L : IntegratedDifferential G 0)
      (u n : ℤ) (m : ℕ) (w : Integers) (p : SignedParameter five origin a b u w),
      PowerSeries.constantCoeff S=1 ∧ S*G=1 ∧
      S^2=(1+PowerSeries.C origin*PowerSeries.X^2)^5+PowerSeries.C (curveConstant five)*PowerSeries.X^10 ∧
      a+b=17^4*u^5 ∧ u=5^m*n ∧ 0<m ∧ ¬(5:ℤ) ∣ n ∧
      let T := (u:R)*(p.unit:R)
      xCoord T=4*diskMap (ι five w)/(u:U)^2 ∧ yCoord T=16*((a:U)-b)/(u:U)^5 ∧
      ∀ (point : R → J) (logarithm : J →+ W) (chart : R × R →+ W) (kummer : J →+ Classes),
        Continuous logarithm → Continuous chart →
        Function.Injective (fun P : J => (5:ℕ) • P) →
        (∀ P, logarithm P=0 → IsOfFinAddOrder P) →
        (∀ t, logarithm (point t)=chart (D.value 0 t,L.value 0 t)) →
        (∀ t, kummer (point t)=ordinaryClass t) →
        ∃ Q : J, (5^m:ℕ) • Q=point T ∧ kummer Q≠0 := by
  obtain ⟨S,G,D,L,u,n,m,w,p,h0,hg,hs,hab,hu,hm,hn,ho,division⟩ :=
    of_integer_solution (J:=J) (W:=W) nonzero prim eqn h17 odd
  have un : u≠0 := by
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (fun e => hn (e ▸ dvd_zero _))
  obtain ⟨hx,hy⟩ := integer_coordinates p un ho
  refine ⟨S,G,D,L,u,n,m,w,p,h0,hg,hs,hab,hu,hm,hn,hx,hy,?_⟩
  intro point logarithm chart kummer cont cc inject kernel coords evals
  let double : J →+ Classes :=
    { toFun := fun x => (2:ℕ) • kummer x
      map_zero' := by rw [map_zero]; exact nsmul_zero (M:=Classes) 2
      map_add' := by intro x y; rw [map_add]; exact nsmul_add (kummer x) (kummer y) 2 }
  have vals (i : Fin 16) : double (point (sample traceLift i))=sampleClass i := by
    change (2:ℕ) • kummer (point (sample traceLift i))=_
    rw [evals,signed_is_double]
  obtain ⟨Q,hQ,hk⟩ := division point logarithm chart double cont cc inject kernel coords vals
  exact ⟨Q,hQ,fun h => hk (by change (2:ℕ) • kummer Q=0; rw [h]; exact nsmul_zero (M:=Classes) 2)⟩

end
end Proofs.Beal.SeventeenLocalCurveCharacter
