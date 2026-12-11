module

public import Proofs.Beal.SeventeenOddUnramifiedDisk
public import Proofs.Beal.SeventeenSampleCharacter
import all Proofs.Beal.SeventeenSampleCharacter
import all Proofs.Beal.SeventeenLocalDivisionPoint
import Mathlib.Tactic

/-! # The signed weighted obstruction on the odd unramified twist -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddUnramifiedSamples
open SeventeenUnitSieve Mod25 SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenTraceField
open SeventeenOcticPrimitives SeventeenOcticSamples SeventeenSampleCharacter SeventeenEvenEndpoint SeventeenOddUnramifiedDisk

noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five

/-- The two twist constants differ in characteristic zero, but agree modulo five. -/
theorem old_constant : curveConstant five=(32*17^3)^2*twist := by
  apply (delta_unit five).mul_left_cancel
  have e := twist_eq
  dsimp only [delta] at e
  linear_combination constant_eq five - (256*17^6)*e

theorem same_center_residue : residue xOrigin=residue origin := by
  have small : (32*17^3 : κ five)=1 := by linear_combination 31443*(CharP.cast_eq_zero (κ five) 5)
  simp only [xOrigin,origin,old_constant,map_pow,map_neg,map_mul,map_ofNat,small,one_pow,one_mul]

theorem columns (P : Primitives) (i : Fin 16) :
    (residue (P.D.value 0 (sample traceLift i)),residue (P.I.value 0 (sample traceLift i)))=columnPair i := by
  obtain ⟨d,l⟩ := P.moments 0 (sample traceLift i)
  simp only [ite_true,same_center_residue] at d l
  exact Prod.ext d l

theorem weighted_moments (P : Primitives) :
    (∑ i : Fin 16, weight i • (residue (P.D.value 0 (sample traceLift i)),
      residue (P.I.value 0 (sample traceLift i))))=(0,1) := by
  simp only [columns,SeventeenLocalDivisionPoint.weighted_columns]

section
variable {D : Type*} [CommRing D] (φ : R →+* D) (z : D)

def oddBranch : D := 17*φ half*φ (↑(delta_unit five).unit⁻¹:R)*(2*z-φ traceLift)

def sampleValue (e : ℤ) : D :=
  ((List.range 16).map fun i =>
    let T := sample traceLift i
    (φ (signedY T)+(e:D)*oddBranch φ z*φ T^5)^weight i).prod

theorem branch_mul : φ delta*oddBranch φ z=17*φ half*(2*z-φ traceLift) := by
  have hi : delta*(↑(delta_unit five).unit⁻¹:R)=1 := by
    simpa only [delta,IsUnit.unit_spec] using (delta_unit five).unit.mul_inv
  have e := congrArg φ hi
  simp only [map_mul,map_one] at e
  dsimp only [oddBranch]
  linear_combination 17*φ half*(2*z-φ traceLift)*e

theorem branch_equations (hz : z^2=φ traceLift*z-1) :
    (2*(1-z))*oddBranch φ z=17*(1+z) ∧ (oddBranch φ z)^2=φ twist := by
  have hh := congrArg φ two_half
  simp only [map_mul,map_one,map_ofNat] at hh
  have hd : φ delta=2-φ traceLift := by rw [delta,map_sub,map_ofNat]; rfl
  have hb : (2*φ delta)*oddBranch φ z=17*(2*z-φ traceLift) := by
    linear_combination 2*branch_mul φ z+17*(2*z-φ traceLift)*hh
  have dunit : IsUnit (φ delta) := (delta_unit five).map φ
  constructor
  · apply dunit.mul_left_cancel
    rw [hd] at hb ⊢
    linear_combination (1-z)*hb-34*hz
  · have two : IsUnit (2:D) := by simpa only [map_ofNat] using two_unit.map φ
    apply ((two.mul dunit).pow 2).mul_left_cancel
    have hs := congrArg (fun x : D => x^2) hb
    have hc := congrArg φ twist_eq
    simp only [map_mul,map_neg,map_ofNat,map_pow,map_add] at hc
    change 4*φ delta*φ twist= -(17^2*(2+φ traceLift)) at hc
    rw [hd] at hs hc ⊢
    linear_combination hs-(2-φ traceLift)*hc+1156*hz

variable [Algebra (ZMod 25) D]
private theorem mapped_ordinate (T : R) :
    φ (signedY T)=1+13*(φ (rad T)-1) := by
  obtain ⟨S,hs⟩ := (residue_zero_iff (signedY T-1)).mp
    (by rw [map_sub,(signedY_spec T).2,map_one,sub_self])
  have e : φ (signedY T)=1+5*φ S := by
    have h := congrArg φ hs
    simp only [map_sub,map_mul,map_one,map_ofNat] at h
    linear_combination h
  rw [←(signedY_spec T).1,map_pow,e]
  linear_combination -(5*φ S+13*(φ S)^2)*zero25 (D:=D)
end
end

private def bWord : Pair := (⟨13,19,17,1,8,1,22,24⟩,⟨8,6,8,24,17,24,3,1⟩)
private def constantWord : Coords := ⟨5,23,14,17,11,17,24,8⟩
private def centerWord : Coords := ⟨8,8,16,6,15,9,4,10⟩
private def numWord : Pair := (⟨19,19,11,10,14,1,22,2⟩,⟨19,4,4,11,17,21,18,22⟩)
private def denWord : Pair := (⟨22,1,10,19,20,0,22,23⟩,⟨6,21,21,14,8,4,7,3⟩)
private def testWord : Pair := (⟨3,16,18,1,21,19,22,23⟩,⟨4,14,23,23,21,4,20,16⟩)
private def deltaWord := add (scale 2 one) (scale (-1) tau)

private def signedWord (e : ZMod 25) (i : ℕ) : Pair :=
  let v := realSample i
  let v5 := power v [true,false,true]
  let rad := add (power (add one (mul centerWord (mul v v))) [true,false,true]) (mul constantWord (mul v5 v5))
  let S := add one (scale 13 (add rad (scale (-1) one)))
  plus (embed S) (scalar e (times bWord (embed v5)))

private def productWord (e : ZMod 25) : List ℕ → Pair
  | [] => embed one
  | i::is => times (smallPower (signedWord e i) (weight i)) (productWord e is)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private theorem odd_constants :
    times (embed deltaWord) bWord=scalar (17*13) (plus (scalar 2 gen) (scalar (-1) (embed tau))) ∧
    times bWord bWord=embed constantWord ∧
    power (scale (-1) constantWord) (5^7).bits=centerWord := by decide +kernel
private theorem odd_products :
    productWord (-1) (List.range 16)=numWord ∧ productWord 1 (List.range 16)=denWord := by decide +kernel
private theorem odd_detection :
    times (plus (times (powBits numWord q.bits) denWord)
      (scalar (-1) (times numWord (powBits denWord q.bits)))) testWord=scalar 5 (embed one) := by
  decide +kernel

section
variable {D : Type*} [CommRing D] [Algebra (ZMod 25) D] (φ : R →+* D) (z : D)
  (hz : z^2=φ traceLift*z-1)
include hz in
private theorem eval_branch : ev (tr φ) z bWord=oddBranch φ z := by
  have ht := trace_zero φ
  have h := congrArg φ two_half
  simp only [map_mul,map_ofNat,map_one] at h
  have e : φ half=13 := by linear_combination 13*h-(φ half)*zero25 (D:=D)
  have w := congrArg (ev (tr φ) z) odd_constants.1
  simp only [evTimes _ _ ht hz,fromReal,evScalar,evPlus,evGen,deltaWord,eval_add,eval_scale,
    evOne,tau,eval_shift _ ht,map_ofNat,map_neg,map_one,map_mul,mul_one] at w
  apply ((delta_unit five).map φ).mul_left_cancel
  change φ delta * _ = φ delta * _
  rw [branch_mul, e]
  rw [show φ delta=2-φ traceLift by rw [delta,map_sub,map_ofNat]; rfl]
  simpa only [tr,neg_one_mul,sub_eq_add_neg] using w


include hz in
private theorem eval_constant : eval (tr φ) constantWord=φ twist := by
  have h := congrArg (ev (tr φ) z) odd_constants.2.1
  rw [evTimes _ _ (trace_zero φ) hz,eval_branch φ z hz,fromReal,←pow_two,(branch_equations φ z hz).2] at h
  exact h.symm

include hz in
private theorem eval_center : eval (tr φ) centerWord=φ xOrigin := by
  rw [←odd_constants.2.2,eval_power _ (trace_zero φ),eval_scale,map_neg,map_one,
    show exponent ((5:ℕ)^7).bits=(5:ℕ)^7 by decide,eval_constant φ z hz,neg_one_mul,xOrigin,map_pow,map_neg]

include hz in
private theorem eval_signed (e : ℤ) (i : ℕ) :
    ev (tr φ) z (signedWord (e:ZMod 25) i)=
      φ (signedY (sample traceLift i))+(e:D)*oddBranch φ z*φ (sample traceLift i)^5 := by
  have ht := trace_zero φ
  have hs : sample (tr φ) i=φ (sample traceLift i) := by
    simp only [sample,map_natCast,map_add,map_mul,map_pow,tr]
  simp only [signedWord,evPlus,fromReal,evScalar,evTimes _ _ ht hz,eval_add,eval_scale,eval_power _ ht,
    eval_mul _ ht,evSample _ ht,hs,evOne,eval_branch φ z hz,eval_center φ z hz,eval_constant φ z hz,
    map_intCast,map_ofNat,map_neg,map_one,show exponent [true,false,true]=5 by rfl]
  rw [mapped_ordinate]
  simp only [rad,map_add,map_pow,map_mul,map_one]
  ring

include hz in
private theorem eval_product (e : ℤ) :
    ev (tr φ) z (productWord (e:ZMod 25) (List.range 16))=sampleValue φ z e := by
  unfold sampleValue
  generalize List.range 16=l
  induction l with
  | nil => simp [productWord,fromReal,evOne]
  | cons i l ih => simp only [productWord,evTimes _ _ (trace_zero φ) hz,evSmall _ _ (trace_zero φ) hz,
      eval_signed φ z hz,ih,List.map_cons,List.prod_cons]

include hz in
theorem obstruction (hn : (5:D)≠0) (frob : ∀ y : D, (5:D) ∣ y^q-y) :
    ¬∃ y : D, sampleValue φ z (-1)=sampleValue φ z 1*y^5 := by
  have cert := congrArg (ev (tr φ) z) odd_detection
  simp only [evTimes _ _ (trace_zero φ) hz,evPlus,evScalar,evBits _ _ (trace_zero φ) hz,fromReal,evOne,
    map_neg,map_one,map_ofNat,show exponent q.bits=q by decide,mul_one] at cert
  have n := eval_product φ z hz (-1)
  have d := eval_product φ z hz 1
  rw [Int.cast_neg,Int.cast_one,odd_products.1] at n
  rw [Int.cast_one,odd_products.2] at d
  rw [n,d] at cert
  rintro ⟨y,hy⟩
  obtain ⟨u,hu⟩ := frob y
  have lift : y^q=y+5*u := by linear_combination hu
  have lift5 : (y^q)^5=y^5 := by
    rw [lift]
    linear_combination (y^4*u+10*y^3*u^2+50*y^2*u^3+125*y*u^4+125*u^5)*zero25 (D:=D)
  rw [hy,mul_pow,pow_right_comm y 5 q,lift5] at cert
  exact hn (by linear_combination -cert)
end

attribute [local instance] SeventeenSampleCharacter.residueAlgebra in
/-- The conductor-17 integer residue ring modulo 25 contains no fifth root for
the quotient of the sixteen weighted odd unramified evaluations. -/
theorem actual_obstruction : ¬∃ y : Residues,
    sampleValue comparison root17 (-1)=sampleValue comparison root17 1*y^5 := by
  apply obstruction comparison root17 quadratic five_ne_zero
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := integral_frobenius a
  exact ⟨mk17 25 b,by simpa only [map_sub,map_pow,map_mul,map_ofNat] using congrArg (mk17 25) hb⟩

end Proofs.Beal.SeventeenOddUnramifiedSamples
