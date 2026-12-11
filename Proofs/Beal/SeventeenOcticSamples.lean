module

public import Proofs.Beal.SeventeenOcticPrimitives
public import Proofs.Beal.SeventeenRamifiedTangent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Weighted primitive values of the sixteen actual octic disk samples -/

@[expose] public section
namespace Proofs.Beal.SeventeenOcticSamples

open SeventeenTraceField SeventeenRamifiedParameter SeventeenFiveCompletion
open SeventeenUnitSieve Mod25 SeventeenDiskPrimitives SeventeenOcticPrimitives
open scoped PowerSeries
open PowerSeries

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable local instance : Field (κ five) := Ideal.Quotient.field five
private noncomputable instance : Algebra (ZMod 25) (κ five) :=
  (ZMod.castHom (by decide : 5∣25) (κ five)).toAlgebra

private def zeroWord : Coords := ⟨0,0,0,0,0,0,0,0⟩
private def tau : Coords := shift one
private def originWord : Coords := ⟨3,3,1,1,0,4,4,0⟩
private def monomial : ℕ → Coords
  | 0 => one
  | n+1 => shift (monomial n)

def index (i : ℕ) := SeventeenRamifiedTangent.seeds[i]!-1
def weight (i : ℕ) := SeventeenRamifiedTangent.weights[i]!

def sample {D : Type*} [CommRing D] (t : D) (i : ℕ) : D :=
  let n := index i
  ((1+n/8:ℕ):D)*t^(n%8)+t^(n/8%8)

private def sampleWord (i : ℕ) : Coords :=
  let n := index i
  add (scale ((1+n/8:ℕ):ZMod 25) (monomial (n%8))) (monomial (n/8%8))

private def first (w : Coords) : Coords :=
  add (scale 17 (power w [true,true])) (scale (-13) (mul originWord (power w [true,false,true])))

private def second (w : Coords) : Coords :=
  add w (scale (-1) (mul (mul originWord originWord) (power w [true,false,true])))

private def total (f : ℕ → Coords) : List ℕ → Coords
  | [] => zeroWord
  | i::is => add (scale (weight i) (f i)) (total f is)

private theorem origin_certificate :
    add (mul (add (scale 2 one) (scale (-1) tau)) (power originWord [true,false,true]))
      (scale (-(2^8*17^8)) (add (scale 2 one) tau)) = scale 5 ⟨3,0,2,4,1,2,1,0⟩ := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem moment_certificate :
    total (first ∘ sampleWord) (List.range 16) = scale 5 ⟨3,0,1,1,4,0,4,1⟩ ∧
    total (second ∘ sampleWord) (List.range 16) = add one (scale 5 ⟨2,2,3,2,0,2,3,2⟩) := by
  decide +kernel

noncomputable def traceLift : R := ι five integralTrace
private noncomputable abbrev t : κ five := residue traceLift

private theorem root : traceRelation t=0 := by
  simpa [t,traceLift,traceRelation,map_ofNat] using congrArg (residue.comp (ι five)) trace_is_root

private theorem eval_one : eval t one=1 := by simp [eval,one]
private theorem eval_zero : eval t zeroWord=0 := by simp [eval,zeroWord]
private theorem eval_monomial (n : ℕ) : eval t (monomial n) = t^n := by
  induction n with
  | zero => simpa [monomial] using eval_one
  | succ n ih => rw [monomial,eval_shift t root,ih,pow_succ']

private theorem eval_sample (i : ℕ) : eval t (sampleWord i)=residue (sample traceLift i) := by
  simp only [sampleWord,eval_add,eval_scale,map_natCast,eval_monomial,sample,
    map_add,map_mul,map_pow,t]

private theorem eval_origin : eval t originWord=residue origin := by
  let x := eval t originWord
  have h5 : (5:κ five)=0 := CharP.cast_eq_zero (κ five) 5
  have H := congrArg (eval t) origin_certificate
  simp only [eval_add,eval_mul t root,eval_scale,eval_power t root,map_neg,map_mul,map_pow,
    map_ofNat,map_one,eval_one,tau,eval_shift t root,mul_one,h5,zero_mul] at H
  change (2+-1*t)*x^5+ -(2^8*17^8)*(2+t)=0 at H
  have con := congrArg residue (constant_eq five)
  simp only [map_sub,map_mul,map_pow,map_add,map_neg,map_ofNat] at con
  change (2-t)*residue (curveConstant five)= -(2^8*17^8*(2+t)) at con
  have orig := (residue_zero_iff _).mpr origin_congruence
  rw [map_add,map_pow] at orig
  have u := (delta_unit five).map residue
  have un : (2-t)≠0 := by
    change 2-residue ((ι five) integralTrace)≠0
    simpa only [map_sub,map_ofNat] using u.ne_zero
  apply frobenius_inj (κ five) 5
  change x^5=(residue origin)^5
  apply mul_left_cancel₀ un
  linear_combination H+con-(2-t)*orig

private theorem eval_total (f : ℕ → Coords) (l : List ℕ) :
    eval t (total f l)=(l.map (fun i => (weight i:κ five)*eval t (f i))).sum := by
  induction l with
  | nil => simpa [total] using eval_zero
  | cons i l ih => simp only [total,eval_add,eval_scale,map_natCast,ih,List.map_cons,List.sum_cons]

/-- The exact sample parameters and weights of the finite certificate,
evaluated in the residue field of the real octic completion. -/
theorem sample_residues :
    ((List.range 16).map (fun i => let v := residue (sample traceLift i)
      (weight i:κ five)*(v^3/(3:κ five)-residue origin*v^5/(2:κ five)))).sum=0 ∧
    ((List.range 16).map (fun i => let v := residue (sample traceLift i)
      (weight i:κ five)*(v-(residue origin)^2*v^5))).sum=1 := by
  have h5 : (5:κ five)=0 := CharP.cast_eq_zero (κ five) 5
  have h3 : (3:κ five)≠0 := fun h => (by decide : ¬5∣3) ((CharP.cast_eq_zero_iff _ 5 3).mp h)
  have h2 : (2:κ five)≠0 := fun h => (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff _ 5 2).mp h)
  have p3 : (17:κ five)=1/3 := (eq_div_iff h3).mpr (by linear_combination 10*h5)
  have p2 : (13:κ five)=1/2 := (eq_div_iff h2).mpr (by linear_combination 5*h5)
  obtain ⟨hA,hL⟩ := moment_certificate
  have ha := congrArg (eval t) hA
  have hl := congrArg (eval t) hL
  simp only [eval_total,Function.comp_apply,first,second,eval_add,eval_scale,eval_mul t root,
    eval_power t root,eval_sample,eval_origin,map_neg,map_one,map_ofNat,
    h5,zero_mul,eval_one,add_zero] at ha hl
  have i3 : exponent [true,true]=3 := rfl
  have i5 : exponent [true,false,true]=5 := rfl
  rw [i3,i5] at ha
  rw [i5] at hl
  constructor
  · convert ha using 3
    funext i
    rw [p3,p2]
    ring
  · convert hl using 3
    funext i
    ring

/-- Weighted reduction of actual values of an integrated series. -/
noncomputable def weightedValue {G : R⟦X⟧} {r : ℕ} (P : IntegratedDifferential G r) : κ five :=
  ((List.range 16).map (fun i => (weight i:κ five)*residue (P.value 0 (sample traceLift i)))).sum

/-- The two weighted sample values agree, up to the explicit nonzero
prime-field scalar, with the normalized pair forced by the integer equation. -/
theorem matches_integer_point {a b c : ℤ} (nonzero : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) :
    ∃ (S G : R⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0)
      (u n : ℤ) (m : ℕ) (w : Integers) (v : SignedParameter five origin a b u w),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      a+b=17^4*u^5 ∧ 0<m ∧ u=5^m*n ∧
      let T := (u:R)*(v.unit:R)
      let V := (n:R)*(v.unit:R)
      let s := ZMod.castHom (dvd_refl 5) (κ five) (tangentScalar a n)
      T=5^m*V ∧ ordinate T=16*((a:R)-b)*(v.unit:R)^5 ∧
      (5:R)^m*A.value m V=A.value 0 T ∧ (5:R)^m*L.value m V=L.value 0 T ∧
      weightedValue A=0 ∧ weightedValue L=1 ∧
      residue (A.value m V)=s*weightedValue A ∧
      residue (L.value m V)=s*weightedValue L ∧ s≠0 := by
  obtain ⟨S,G,A,L,h0,hinv,hsq,samples,u,n,m,w,v,hs,hm,hn,_,hT,hord,hA,hL,hAr,hLr,hNZ⟩ :=
    solution_and_samples nonzero prim eqn h17 odd
  have wa : weightedValue A=0 := by
    unfold weightedValue
    simpa only [fun i => (samples (sample traceLift i)).1] using sample_residues.1
  have wl : weightedValue L=1 := by
    unfold weightedValue
    simpa only [fun i => (samples (sample traceLift i)).2] using sample_residues.2
  exact ⟨S,G,A,L,u,n,m,w,v,h0,hinv,hsq,hs,hm,hn,hT,hord,hA,hL,wa,wl,
    by simpa only [wa,mul_zero] using hAr,by simpa only [wl,mul_one] using hLr,hNZ⟩

/-! ## Spanning both residue coordinates -/

private noncomputable instance : Algebra (ZMod 5) (κ five) :=
  (ZMod.castHom (dvd_refl 5) (κ five)).toAlgebra

private def fifths (x : Coords) : Coords :=
  let d (a : ZMod 25) : ZMod 25 := (a.val/5:ℕ)
  ⟨d x.c0,d x.c1,d x.c2,d x.c3,d x.c4,d x.c5,d x.c6,d x.c7⟩

private def difference (a b : Coords) := add a (scale (-1) b)
private def agrees (a b : Coords) : Bool :=
  let v := difference a b
  decide (v=scale 5 (fifths v))

private theorem eval_agrees {a b : Coords} (h : agrees a b=true) : eval t a=eval t b := by
  have eq := of_decide_eq_true h
  have he := congrArg (eval t) eq
  have h5 : (5:κ five)=0 := CharP.cast_eq_zero _ 5
  simp only [difference,eval_add,eval_scale,map_neg,map_one,map_ofNat,h5,zero_mul] at he
  linear_combination he

private theorem long_orbit : t^625≠t := by
  let w : Coords := ⟨3,1,2,0,1,0,4,2⟩
  have check : agrees (mul (difference (power tau (625:ℕ).bits) tau) w) one=true := by decide +kernel
  have h := eval_agrees check
  simp only [eval_mul t root,difference,eval_add,eval_scale,map_neg,map_one,
    eval_power t root,tau,eval_shift t root,eval_one,mul_one,
    show exponent (625:ℕ).bits=625 by decide] at h
  intro short
  rw [short] at h
  simp at h

private noncomputable instance : Finite (κ five) := Nat.finite_of_card_ne_zero (residue_size ▸ by decide)

private theorem residue_basis : ∃ P : PowerBasis (ZMod 5) (κ five), P.gen=t ∧ P.dim=8 := by
  classical
  let F := ZMod 5
  let M := IntermediateField.adjoin F {t}
  have degree : Module.finrank F (κ five)=8 := by
    have h := Module.natCard_eq_pow_finrank (K:=F) (V:=κ five)
    rw [residue_size,show Nat.card F=5 by rw [Nat.card_eq_fintype_card]; exact ZMod.card 5] at h
    exact (Nat.pow_right_injective (by decide : 1<5)) h.symm
  have divides := Module.finrank_dvd_finrank_right F M (κ five)
  rw [degree] at divides
  let f := Module.finrank F M
  have pos : 0<f := Module.finrank_pos
  have small : f≤8 := Nat.le_of_dvd (by decide) divides
  have check : ∀ i : Fin 9, (i.val ∣ 8) → i.val=8 ∨ (i.val ∣ 4) := by decide
  have size : f=8 := by
    rcases check ⟨f,by omega⟩ divides with e|⟨d,hd⟩
    · exact e
    exfalso
    let g : M := IntermediateField.AdjoinSimple.gen F t
    let : Fintype M := Fintype.ofFinite _
    have cf : Fintype.card M=5^f := by
      rw [Module.card_eq_pow_finrank (K:=F),show Fintype.card F=5 by exact ZMod.card 5]
    have per := FiniteField.pow_card_pow d g
    rw [cf,←pow_mul,←hd] at per
    exact long_orbit (congrArg Subtype.val per)
  have tower := Module.finrank_mul_finrank F M (κ five)
  change f*Module.finrank M (κ five)=_ at tower
  rw [size,degree] at tower
  have full : M=⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)
  let P := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R:=F) t) full
  exact ⟨P,PowerBasis.ofAdjoinSimpleEqTop_gen _ _,P.finrank.symm.trans degree⟩

private def inverseColumns : Array (Array ℕ) := #[
  #[2,0,2,0,1,3,3,0,4,4,0,0,2,1,1,3],
  #[0,1,1,1,1,1,4,0,1,2,3,2,2,2,3,3],
  #[0,1,0,2,1,4,0,0,4,0,1,4,2,3,0,3],
  #[1,1,4,3,1,2,1,0,1,0,4,1,2,4,2,3],
  #[1,1,1,2,3,0,1,0,2,3,1,4,1,0,2,2],
  #[4,2,0,0,1,0,2,0,4,4,1,0,2,0,4,3],
  #[1,0,4,1,1,2,1,0,0,2,4,2,2,4,2,3],
  #[1,2,2,4,2,2,2,0,0,1,0,3,4,4,4,3],
  #[2,2,4,4,3,0,3,2,1,0,1,0,1,2,4,0],
  #[0,3,1,1,0,0,0,4,2,3,0,3,3,1,2,3],
  #[1,0,4,1,1,1,0,3,4,2,0,4,1,0,3,4],
  #[4,0,1,2,0,2,1,0,2,2,2,2,3,0,1,0],
  #[3,0,4,3,2,0,3,3,1,1,1,3,2,4,0,3],
  #[4,4,0,4,0,3,1,0,3,2,1,4,1,3,4,3],
  #[1,0,4,4,4,4,4,4,2,0,1,0,0,1,1,1],
  #[0,3,4,2,2,4,4,2,0,4,4,0,1,3,3,1]]

private def coeff (j i : Fin 16) := (inverseColumns[j.val]!)[i.val]!
private def wordSum (ws : List Coords) := ws.foldr add zeroWord

private def combination (f : Coords → Coords) (j : Fin 16) :=
  wordSum (List.ofFn (fun i : Fin 16 => scale (coeff j i) (f (sampleWord i))))

private def targetA (j : Fin 16) := if j.val<8 then monomial j.val else zeroWord
private def targetL (j : Fin 16) := if j.val<8 then zeroWord else monomial (j.val-8)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
private theorem all_columns : ∀ j : Fin 16,
    agrees (combination first j) (targetA j)=true ∧
    agrees (combination second j) (targetL j)=true := by decide +kernel

private theorem eval_words (ws : List Coords) : eval t (wordSum ws)=(ws.map (eval t)).sum := by
  induction ws with
  | nil => exact eval_zero
  | cons a l ih => exact (eval_add t a (wordSum l)).trans (congrArg (eval t a+·) ih)

private theorem eval_combination (f : Coords → Coords) (j : Fin 16) :
    eval t (combination f j)=∑ i : Fin 16, (coeff j i:κ five)*eval t (f (sampleWord i)) := by
  rw [combination,eval_words,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,eval_scale,map_natCast]

/-- The reductions of the two primitive values at the sixteen specified parameters. -/
noncomputable def columnPair (i : Fin 16) : κ five × κ five :=
  let v := residue (sample traceLift i)
  (v^3/(3:κ five)-residue origin*v^5/(2:κ five),v-(residue origin)^2*v^5)

private theorem eval_pair (i : Fin 16) :
    eval t (first (sampleWord i))=(columnPair i).1 ∧
    eval t (second (sampleWord i))=(columnPair i).2 := by
  have h5 : (5:κ five)=0 := CharP.cast_eq_zero _ 5
  have h3 : (3:κ five)≠0 := fun h => (by decide : ¬5∣3) ((CharP.cast_eq_zero_iff _ 5 3).mp h)
  have h2 : (2:κ five)≠0 := fun h => (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff _ 5 2).mp h)
  have p3 : (17:κ five)=1/3 := (eq_div_iff h3).mpr (by linear_combination 10*h5)
  have p2 : (13:κ five)=1/2 := (eq_div_iff h2).mpr (by linear_combination 5*h5)
  simp only [first,second,eval_add,eval_mul t root,eval_scale,eval_power t root,eval_origin,
    eval_sample,map_ofNat,map_neg,map_one,show exponent [true,true]=3 by rfl,
    show exponent [true,false,true]=5 by rfl,columnPair,p3,p2]
  constructor <;> ring

private theorem axes_member (j : Fin 16) :
    (eval t (targetA j),eval t (targetL j)) ∈ Submodule.span (ZMod 5) (Set.range columnPair) := by
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => (coeff j i:ZMod 5),?_⟩
  have a := eval_agrees (all_columns j).1
  have b := eval_agrees (all_columns j).2
  rw [eval_combination] at a b
  apply Prod.ext
  · simp only [Nat.cast_smul_eq_nsmul,Prod.fst_sum]
    change (∑ i, coeff j i • (columnPair i).1)=_
    simpa only [nsmul_eq_mul,fun i => (eval_pair i).1] using a
  · simp only [Nat.cast_smul_eq_nsmul,Prod.snd_sum]
    change (∑ i, coeff j i • (columnPair i).2)=_
    simpa only [nsmul_eq_mul,fun i => (eval_pair i).2] using b

/-- Every possible pair in the actual residue field is a sum of the sixteen
columns with ordinary nonnegative integer coefficients. -/
theorem spans_residues (v : κ five × κ five) :
    ∃ c : Fin 16 → ℕ, ∑ i, c i • columnPair i=v := by
  classical
  let F := ZMod 5
  let U := Submodule.span F (Set.range columnPair)
  obtain ⟨P,gen,dim⟩ := residue_basis
  have generate (L : κ five →ₗ[F] (κ five × κ five))
      (axes : ∀ j : Fin 8, L (t^j.val)∈U) (a : κ five) : L a∈U := by
    rw [←P.basis.sum_repr a,map_sum]
    apply U.sum_mem
    intro i _
    rw [map_smul]
    apply U.smul_mem
    rw [PowerBasis.coe_basis,gen]
    exact axes ⟨i.val,dim ▸ i.isLt⟩
  have left (i : Fin 8) := axes_member (⟨i.val,by omega⟩ : Fin 16)
  have right (i : Fin 8) := axes_member (⟨8+i.val,by omega⟩ : Fin 16)
  have ha : (v.1,0)∈U := generate (LinearMap.inl F _ _) (fun i => by
    simpa [targetA,targetL,i.isLt,eval_monomial,eval_zero] using left i) v.1
  have hb : (0,v.2)∈U := generate (LinearMap.inr F _ _) (fun i => by
    simpa [targetA,targetL,eval_monomial,eval_zero] using right i) v.2
  have hv : v∈U := by simpa using U.add_mem ha hb
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  refine ⟨fun i => (c i).val,?_⟩
  calc
    _ = ∑ i, ((c i).val:ZMod 5) • columnPair i := by simp only [Nat.cast_smul_eq_nsmul]
    _ = v := by simpa only [ZMod.natCast_zmod_val] using hc

noncomputable def reducePair : R × R →+ (κ five × κ five) :=
  residue.toAddMonoidHom.prodMap residue.toAddMonoidHom

private theorem divide_difference (x : R × R) (h : reducePair x=0) :
    ∃ y : R × R, x=(5:ℕ) • y := by
  obtain ⟨a,ha⟩ := (residue_zero_iff x.1).mp (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := (residue_zero_iff x.2).mp (congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext (by simpa [nsmul_eq_mul] using ha) (by simpa [nsmul_eq_mul] using hb)⟩

/-- For any integral lifts of the sample coordinates, a nonnegative integer
combination hits any prescribed target modulo every chosen power of five. -/
theorem approximate (v : Fin 16 → R × R) (hv : ∀ i, reducePair (v i)=columnPair i)
    (target : R × R) (n : ℕ) :
    ∃ c : Fin 16 → ℕ, ∃ err : R × R, target=(∑ i, c i • v i)+(5^n:ℕ) • err := by
  induction n with
  | zero => exact ⟨fun _ => 0,target,by simp⟩
  | succ n ih =>
    obtain ⟨c,err,old⟩ := ih
    obtain ⟨d,hd⟩ := spans_residues (reducePair err)
    let step := ∑ i, d i • v i
    have residual : reducePair (err-step)=0 := by
      simp only [map_sub,step,map_sum,map_nsmul,hv,hd,sub_self]
    obtain ⟨next,he⟩ := divide_difference _ residual
    have decomp : err=step+(5:ℕ) • next := by rw [←he]; abel
    refine ⟨fun i => c i+5^n*d i,next,?_⟩
    rw [old,decomp]
    simp only [step,add_nsmul,nsmul_add,mul_nsmul,Finset.smul_sum,Finset.sum_add_distrib,pow_succ]
    simp only [←smul_assoc,smul_eq_mul,Nat.mul_comm (5^n),add_assoc]

/-- The two specific convergent primitives of the octic disk provide those
lifts, so the precision statement applies to the actual sixteen values. -/
theorem primitive_approximation :
    ∃ (S G : R⟦X⟧) (A : IntegratedDifferential G 2) (L : IntegratedDifferential G 0),
      constantCoeff S=1 ∧ S*G=1 ∧ S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10 ∧
      ∀ (target : R × R) (n : ℕ), ∃ c : Fin 16 → ℕ, ∃ err : R × R,
        target=(∑ i, c i • (A.value 0 (sample traceLift i), L.value 0 (sample traceLift i)))+
          (5^n:ℕ) • err := by
  obtain ⟨S,G,A,L,h0,hinv,hsq,vals⟩ := primitive_values
  refine ⟨S,G,A,L,h0,hinv,hsq,fun target n => approximate _ (fun i => ?_) target n⟩
  have e := vals 0 (sample traceLift i)
  apply Prod.ext
  · change residue (A.value 0 (sample traceLift i))=_
    simpa only [columnPair,ite_true] using e.1
  · change residue (L.value 0 (sample traceLift i))=_
    simpa only [columnPair,ite_true] using e.2

end Proofs.Beal.SeventeenOcticSamples
