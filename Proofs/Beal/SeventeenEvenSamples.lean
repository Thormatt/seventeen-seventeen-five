module

public import Proofs.Beal.SeventeenEvenDiskDifference
import Mathlib.Tactic

/-! # Sample moments and generation for the actual even twist -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenSamples

open SeventeenUnitSieve Mod25 SeventeenTraceField SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenOcticPrimitives SeventeenOcticSamples SeventeenEvenEndpoint SeventeenEvenDiskDifference
noncomputable section
abbrev k := κ five
local instance : Field k := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Algebra (ZMod 25) k := (ZMod.castHom (by decide : 5∣25) k).toAlgebra

private abbrev t := residue traceLift
private theorem rt : traceRelation t=0 := by
  simpa [t,traceLift,traceRelation,map_ofNat] using congrArg (residue.comp (ι five)) trace_is_root
private theorem zero5 : (5:k)=0 := CharP.cast_eq_zero _ _
private theorem ne2 : (2:k)≠0 := mt (CharP.cast_eq_zero_iff _ 5 2).mp (by decide)
private theorem ne3 : (3:k)≠0 := mt (CharP.cast_eq_zero_iff _ 5 3).mp (by decide)

def weight (i : ℕ) : ℕ := (#[1,1,4,1,0,1,3,1,4,4,1,2,4,1,3,4] : Array ℕ)[i]!

private def zWord : Coords := ⟨0,0,0,0,0,0,0,0⟩
private def tau := shift one
private def dw := add (scale 2 one) (scale (-1) tau)
private def cw : Coords := ⟨15,10,3,2,9,15,20,12⟩
private def wordPow (x : Coords) : ℕ → Coords
  | 0 => one
  | j+1 => mul (wordPow x j) x
private def sampleW (i : ℕ) : Coords :=
  let n := index i
  add (scale ((1+n/8:ℕ):ZMod 25) (wordPow tau (n%8))) (wordPow tau (n/8%8))
private def momentA (v : Coords) :=
  add (scale 17 (wordPow v 3)) (scale (-13) (mul cw (wordPow v 5)))
private def momentI (v : Coords) :=
  add v (scale (-1) (mul (mul cw cw) (wordPow v 5)))
private def total (f : Coords → Coords) : List ℕ → Coords
  | [] => zWord
  | i::is => add (scale (weight i) (f (sampleW i))) (total f is)
private def quotient5 (x : Coords) : Coords :=
  let d (c : ZMod 25) : ZMod 25 := (c.val/5 : ℕ)
  ⟨d x.c0,d x.c1,d x.c2,d x.c3,d x.c4,d x.c5,d x.c6,d x.c7⟩
private def equal5 (a b : Coords) : Bool :=
  let diff := add a (scale (-1) b)
  decide (diff=scale 5 (quotient5 diff))

set_option maxRecDepth 30000 in
private theorem certificate :
    equal5 (wordPow cw 5) (scale 19 (mul (wordPow dw 5) (add (scale 2 one) tau))) ∧
    equal5 (power cw (195312:ℕ).bits) (scale (-1) one) ∧
    equal5 (mul dw (total momentA (List.range 16))) one ∧
    equal5 (mul dw (total momentI (List.range 16))) (add dw (scale (-1) cw)) := by
  decide +kernel

private theorem ev_eq {a b : Coords} (h : equal5 a b) : eval t a=eval t b := by
  have e := congrArg (eval t) (of_decide_eq_true h)
  simp only [eval_add,eval_scale,map_neg,map_one,map_ofNat,zero5,zero_mul] at e
  linear_combination e
private theorem eo : eval t one=1 := by simp [eval,one]
private theorem et : eval t tau=t := by rw [tau,eval_shift t rt,eo,mul_one]
private theorem ed : eval t dw=residue delta := by
  simp only [dw,eval_add,eval_scale,map_ofNat,map_neg,map_one,eo,et,delta,map_sub]
  change 2*1+-1*t=2-t
  ring
private theorem ep (x : Coords) (m : ℕ) : eval t (wordPow x m)=(eval t x)^m := by
  induction m with
  | zero => simpa only [wordPow,pow_zero] using eo
  | succ m ih => rw [wordPow,eval_mul t rt,ih,pow_succ]

private theorem ec : eval t cw=residue center := by
  have e := ev_eq certificate.1
  simp only [ep,eval_mul t rt,eval_scale,map_ofNat,eval_add,eo,et,ed] at e
  have h := congrArg residue two_half
  simp only [map_mul,map_ofNat,map_one] at h
  have half19 : (residue half)^2=19 := by
    have s : residue half=13 := by
      apply mul_left_cancel₀ ne2
      linear_combination h-5*zero5
    rw [s]
    linear_combination 30*zero5
  apply (frobenius k 5).injective
  change (eval t cw)^5=(residue center)^5
  rw [center_fifth]
  simp only [evenConstant,map_mul,map_neg,map_pow,map_sub,map_ofNat,half19]
  rw [e]
  dsimp only [delta,traceLift,t]
  rw [map_sub,map_ofNat]
  ring

/-- The second moment changes by an invertible additive polynomial for this center. -/
theorem center_character : (residue center)^195312= -1 := by
  have e := ev_eq certificate.2.1
  simpa only [eval_power t rt,ec,show exponent (195312:ℕ).bits=195312 by decide,
    eval_scale,map_neg,map_one,eo,mul_one] using e

private theorem es (i : ℕ) : eval t (sampleW i)=residue (sample traceLift i) := by
  simp only [sampleW,sample,eval_add,eval_scale,map_natCast,ep,et,map_add,map_mul,map_pow]
private theorem esum (f : Coords → Coords) (l : List ℕ) :
    eval t (total f l)=(l.map fun i => (weight i:k)*eval t (f (sampleW i))).sum := by
  induction l with
  | nil => simp [total,eval,zWord]
  | cons i l ih => simp only [total,eval_add,eval_scale,map_natCast,ih,List.map_cons,List.sum_cons]

def column (i : Fin 16) : k × k :=
  let v := residue (sample traceLift i)
  (v^3/3-residue center*v^5/2,v-(residue center)^2*v^5)

/-- These two residue coordinates are the values of the actual primitives at a sample. -/
theorem primitive_columns (P : Primitives) (i : Fin 16) :
    (residue (P.D.value 0 (sample traceLift i)),residue (P.I.value 0 (sample traceLift i))) =
      column i :=
  Prod.ext (P.moments _).1 (P.moments _).2

private theorem ofFn16 (f : ℕ → k) :
    (List.ofFn fun i : Fin 16 => f i) = (List.range 16).map f := by
  apply List.ext_getElem <;> simp only [List.length_ofFn,List.length_map,List.length_range,
    List.getElem_ofFn,List.getElem_map,List.getElem_range,implies_true]

/-- The stated weights match the direction computed by the two genuine
primitive differences, before multiplication by the solution's prime-field scalar. -/
theorem weighted_columns :
    ∑ i : Fin 16, weight i • column i =
      (1/residue delta,(residue delta-residue center)/residue delta) := by
  have hA := ev_eq certificate.2.2.1
  have hI := ev_eq certificate.2.2.2
  have p3 : (17:k)=1/3 := (eq_div_iff ne3).mpr (by linear_combination 10*zero5)
  have p2 : (13:k)=1/2 := (eq_div_iff ne2).mpr (by linear_combination 5*zero5)
  have first (i : ℕ) : eval t (momentA (sampleW i))=
      (residue (sample traceLift i))^3/3-residue center*(residue (sample traceLift i))^5/2 := by
    rw [momentA,eval_add,eval_scale,eval_scale,eval_mul t rt,ep,ep,es,ec,map_neg,map_ofNat,map_ofNat,p3,p2]
    ring
  have second (i : ℕ) : eval t (momentI (sampleW i))=
      residue (sample traceLift i)-(residue center)^2*(residue (sample traceLift i))^5 := by
    simp only [momentI,eval_add,eval_scale,eval_mul t rt,ep,es,ec,map_neg,map_one]
    ring
  simp only [eval_mul t rt,ed,esum,first,eo] at hA
  simp only [eval_mul t rt,ed,esum,second,eval_add,eval_scale,ec,map_neg,map_one,neg_one_mul] at hI
  rw [←ofFn16] at hA hI
  have den : residue delta≠0 := ((delta_unit five).map residue).ne_zero
  apply Prod.ext
  · rw [Prod.fst_sum,eq_div_iff den,mul_comm,←List.sum_ofFn]
    simpa only [column,nsmul_eq_mul,Prod.fst_mul,Prod.fst_natCast] using hA
  · rw [Prod.snd_sum,eq_div_iff den,mul_comm,←List.sum_ofFn]
    simpa only [column,nsmul_eq_mul,Prod.snd_mul,Prod.snd_natCast,sub_eq_add_neg] using hI

/-- The same finite weights apply to every signed solution with its scalar from the
integer equation. The two sums here are values of the actual analytic primitives. -/
theorem solution_samples (P : Primitives) {a b c : ℤ} (nz : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5) (even : (2:ℤ)∣a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers) (E : Endpoint a b u n m w) (T U d i : R),
      a+b=u^5 ∧ a*b=5^(m+1)*n ∧ 0<m ∧ Signed E.X E.Y T ∧ Signed delta (baseY E.sign) U ∧
      P.D.value 0 T-P.D.value 0 U=5^m*d ∧ P.I.value 0 T-P.I.value 0 U=5^m*i ∧
      let r := ZMod.castHom (dvd_refl 5) k (scalar E.sign n u)
      r≠0 ∧ (residue d,residue i)=r • ∑ j : Fin 16, weight j •
        (residue (P.D.value 0 (sample traceLift j)),residue (P.I.value 0 (sample traceLift j))) := by
  obtain ⟨u,n,m,w,E,T,U,d,i,sum,ab,hm,st,su,hd,hi,nz',dir⟩ :=
    solution_difference P nz prim eqn even
  refine ⟨u,n,m,w,E,T,U,d,i,sum,ab,hm,st,su,hd,hi,nz',?_⟩
  simp only [primitive_columns,weighted_columns,dir]
  rw [Prod.smul_mk]
  apply Prod.ext <;> simp only [smul_eq_mul] <;> ring

private def mix (c : k) : k × k →+ k × k where
  toFun v := (v.1-c*v.2^5/2,v.2-c^2*v.2^5)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp only [Prod.fst_add,Prod.snd_add,add_pow_char] <;> ring

private def raw (i : Fin 16) : k × k :=
  let v := residue (sample traceLift i)
  (v^3/3,v)

private theorem even_mix_surjective : Function.Surjective (mix (residue center)) := by
  let : Finite k := Nat.finite_of_card_ne_zero (residue_size ▸ by decide)
  apply Finite.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ h
  have s := congrArg Prod.snd h
  change b-(residue center)^2*b^5=0 at s
  have zb : b=0 := by
    by_contra nz
    have k1 : (residue center)^2*b^4=1 := by
      apply mul_left_cancel₀ nz
      linear_combination -s
    have order : b^390624=1 := by
      apply mul_right_cancel₀ nz
      rw [←pow_succ,one_mul]
      exact frobenius_eight b
    have raised := congrArg (fun a : k => a^97656) k1
    simp only [mul_pow,←pow_mul,one_pow,show 2*97656=195312 by decide,show 4*97656=390624 by decide,
      center_character,order,mul_one] at raised
    exact ne2 (by linear_combination -raised)
  have f := congrArg Prod.fst h
  change a-residue center*b^5/2=0 at f
  simp [zb] at f
  exact Prod.ext f zb

theorem spans (v : k × k) : ∃ c : Fin 16 → ℕ, ∑ i, c i • column i=v := by
  classical
  let : Finite k := Nat.finite_of_card_ne_zero (residue_size ▸ by decide)
  have old (i) : mix (residue origin) (raw i)=columnPair i := rfl
  have new (i) : mix (residue center) (raw i)=column i := rfl
  have onto : Function.Surjective (mix (residue origin)) := by
    intro a
    obtain ⟨c,hc⟩ := spans_residues a
    exact ⟨∑ i, c i • raw i,by rw [map_sum]; simpa only [map_nsmul,old] using hc⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  obtain ⟨y,hy⟩ := even_mix_surjective v
  obtain ⟨c,hc⟩ := spans_residues (mix (residue origin) y)
  have h : ∑ i, c i • raw i=y := inj (by rw [map_sum]; simpa only [map_nsmul,old] using hc)
  refine ⟨c,?_⟩
  rw [←hy,←h,map_sum]
  simp only [map_nsmul,new]

end
end Proofs.Beal.SeventeenEvenSamples
