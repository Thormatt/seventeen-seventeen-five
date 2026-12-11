module

public import Proofs.Beal.SeventeenEvenSamples
public import Proofs.Beal.SeventeenSampleCharacter
import all Proofs.Beal.SeventeenSampleCharacter
import Mathlib.Tactic

/-! # Fifth-power obstruction for the even-curve sample product -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenSampleCharacter
open SeventeenUnitSieve Mod25 SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenOcticSamples SeventeenSampleCharacter SeventeenEvenEndpoint
open SeventeenEvenDiskDifference

noncomputable section
def evenRadicand (T : R) : R := (1+center*T^2)^5+evenConstant*T^10

theorem normalized (T : R) : residue (evenRadicand T)=1 := by
  simp only [evenRadicand,map_add,map_one,map_mul,map_pow,add_pow_char _ _ 5,one_pow,
    mul_pow,center_fifth,←pow_mul]
  ring

def evenOrdinate (T : R) : R := (square_root_one five (evenRadicand T) (normalized T)).choose

theorem ordinate_spec (T : R) : (evenOrdinate T)^2=evenRadicand T ∧ residue (evenOrdinate T)=1 :=
  (square_root_one five (evenRadicand T) (normalized T)).choose_spec.1

theorem signed_ordinate {X Y T : R} (h : Signed X Y T) (curve : Y^2=X^5+evenConstant) :
    Y*T^5=evenOrdinate T :=
  (square_root_one five (evenRadicand T) (normalized T)).choose_spec.2 _ (h.ordinate curve)

section
variable {D : Type*} [CommRing D] (φ : R →+* D) (z : D)

/-- The square root on the even curve obtained from δ³(1+z)/(2(1-z)). -/
def evenBranch : D := φ (half*delta^2)*(2*z-φ traceLift)

def evenValue (e : ℤ) : D :=
  ((List.range 16).map fun i =>
    let T := sample traceLift i
    (φ (evenOrdinate T)+(e:D)*evenBranch φ z*φ T^5)^SeventeenEvenSamples.weight i).prod

theorem branch_equations (hz : z^2=φ traceLift*z-1) :
    (2*(1-z))*evenBranch φ z=φ (delta^3)*(1+z) ∧ (evenBranch φ z)^2=φ evenConstant := by
  have h := congrArg φ two_half
  simp only [map_mul,map_ofNat,map_one] at h
  have hd : φ delta=2-φ traceLift := by rw [delta,map_sub,map_ofNat]; rfl
  simp only [evenBranch,evenConstant,map_mul,map_neg,map_pow,map_sub,map_ofNat,hd]
  constructor
  · linear_combination -(2*φ half*(2-φ traceLift)^2*2)*hz + (2-φ traceLift)^3*(1+z)*h
  · linear_combination 4*(φ half)^2*(2-φ traceLift)^4*hz

variable [Algebra (ZMod 25) D]
private theorem mapped_ordinate (T : R) :
    φ (evenOrdinate T)=1+13*(φ (evenRadicand T)-1) := by
  obtain ⟨S,hs⟩ := (residue_zero_iff (evenOrdinate T-1)).mp
    (by rw [map_sub,(ordinate_spec T).2,map_one,sub_self])
  have e : φ (evenOrdinate T)=1+5*φ S := by
    have h := congrArg φ hs
    simp only [map_sub,map_mul,map_one,map_ofNat] at h
    linear_combination h
  rw [←(ordinate_spec T).1,map_pow,e]
  linear_combination -(5*φ S+13*(φ S)^2)*zero25 (D:=D)
end
end

private def bWord : Pair := (⟨0,23,2,12,0,0,0,0⟩,⟨4,21,1,0,0,0,0,0⟩)
private def constantWord : Coords := ⟨9,7,5,0,5,23,19,0⟩
private def centerWord : Coords := ⟨15,10,3,2,9,15,20,12⟩
private def numWord : Pair := (⟨21,20,17,4,2,14,1,10⟩,⟨12,14,20,16,22,17,1,0⟩)
private def denWord : Pair := (⟨21,7,6,24,18,11,18,11⟩,⟨13,11,5,9,3,8,24,0⟩)
private def testWord : Pair := (⟨1,1,5,21,0,14,5,2⟩,⟨15,20,3,5,10,1,23,2⟩)
private def deltaWord := add (scale 2 one) (scale (-1) tau)

private def signedWord (e : ZMod 25) (i : ℕ) : Pair :=
  let v := realSample i
  let v5 := power v [true,false,true]
  let rad := add (power (add one (mul centerWord (mul v v))) [true,false,true]) (mul constantWord (mul v5 v5))
  let S := add one (scale 13 (add rad (scale (-1) one)))
  plus (embed S) (scalar e (times bWord (embed v5)))

private def productWord (e : ZMod 25) : List ℕ → Pair
  | [] => embed one
  | i::is => times (smallPower (signedWord e i) (SeventeenEvenSamples.weight i)) (productWord e is)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private theorem even_constants :
    bWord=times (embed (scale 13 (mul deltaWord deltaWord)))
      (plus (scalar 2 gen) (scalar (-1) (embed tau))) ∧
    times bWord bWord=embed constantWord ∧
    power (scale (-1) constantWord) (5^7).bits=centerWord := by decide +kernel
private theorem even_products :
    productWord (-1) (List.range 16)=numWord ∧ productWord 1 (List.range 16)=denWord := by decide +kernel
private theorem even_detection :
    times (plus (times (powBits numWord q.bits) denWord)
      (scalar (-1) (times numWord (powBits denWord q.bits)))) testWord=scalar 5 (embed one) := by
  decide +kernel

section
variable {D : Type*} [CommRing D] [Algebra (ZMod 25) D] (φ : R →+* D) (z : D)
  (hz : z^2=φ traceLift*z-1)
include hz in
private theorem eval_branch : ev (tr φ) z bWord=evenBranch φ z := by
  have ht := trace_zero φ
  have h := congrArg φ two_half
  simp only [map_mul,map_ofNat,map_one] at h
  have e : φ half=13 := by linear_combination 13*h-(φ half)*zero25 (D:=D)
  rw [even_constants.1]
  simp only [evTimes (tr φ) z ht hz,fromReal,evScalar,evPlus,evGen,eval_scale,eval_mul _ ht,deltaWord,
    eval_add,evOne,tau,eval_shift _ ht,map_ofNat,map_neg,map_one]
  simp only [tr,evenBranch,delta,map_mul,map_pow,map_sub,map_ofNat,e,traceLift]
  ring

include hz in
private theorem eval_constant : eval (tr φ) constantWord=φ evenConstant := by
  have h := congrArg (ev (tr φ) z) even_constants.2.1
  rw [evTimes _ _ (trace_zero φ) hz,eval_branch φ z hz,fromReal,←pow_two,(branch_equations φ z hz).2] at h
  exact h.symm

include hz in
private theorem eval_center : eval (tr φ) centerWord=φ center := by
  rw [←even_constants.2.2,eval_power _ (trace_zero φ),eval_scale,map_neg,map_one,
    show exponent ((5:ℕ)^7).bits=(5:ℕ)^7 by decide,eval_constant φ z hz,neg_one_mul,center,map_pow,map_neg]

include hz in
private theorem eval_signed (e : ℤ) (i : ℕ) :
    ev (tr φ) z (signedWord (e:ZMod 25) i)=
      φ (evenOrdinate (sample traceLift i))+(e:D)*evenBranch φ z*φ (sample traceLift i)^5 := by
  have ht := trace_zero φ
  have hs : sample (tr φ) i=φ (sample traceLift i) := by
    simp only [sample,map_natCast,map_add,map_mul,map_pow,tr]
  simp only [signedWord,evPlus,fromReal,evScalar,evTimes _ _ ht hz,eval_add,eval_scale,eval_power _ ht,
    eval_mul _ ht,evSample _ ht,hs,evOne,eval_branch φ z hz,eval_center φ z hz,eval_constant φ z hz,
    map_intCast,map_ofNat,map_neg,map_one,show exponent [true,false,true]=5 by rfl]
  rw [mapped_ordinate]
  simp only [evenRadicand,map_add,map_pow,map_mul,map_one]
  ring

include hz in
private theorem eval_product (e : ℤ) :
    ev (tr φ) z (productWord (e:ZMod 25) (List.range 16))=evenValue φ z e := by
  unfold evenValue
  generalize List.range 16=l
  induction l with
  | nil => simp [productWord,fromReal,evOne]
  | cons i l ih => simp only [productWord,evTimes _ _ (trace_zero φ) hz,evSmall _ _ (trace_zero φ) hz,
      eval_signed φ z hz,ih,List.map_cons,List.prod_cons]

include hz in
theorem obstruction (hn : (5:D)≠0) (frob : ∀ y : D, (5:D) ∣ y^q-y) :
    ¬∃ y : D, evenValue φ z (-1)=evenValue φ z 1*y^5 := by
  have cert := congrArg (ev (tr φ) z) even_detection
  simp only [evTimes _ _ (trace_zero φ) hz,evPlus,evScalar,evBits _ _ (trace_zero φ) hz,fromReal,evOne,
    map_neg,map_one,map_ofNat,show exponent q.bits=q by decide,mul_one] at cert
  have n := eval_product φ z hz (-1)
  have d := eval_product φ z hz 1
  rw [Int.cast_neg,Int.cast_one,even_products.1] at n
  rw [Int.cast_one,even_products.2] at d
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
the quotient of the sixteen weighted even-curve evaluations. -/
theorem actual_obstruction : ¬∃ y : Residues,
    evenValue comparison root17 (-1)=evenValue comparison root17 1*y^5 := by
  apply obstruction comparison root17 quadratic five_ne_zero
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := integral_frobenius a
  exact ⟨mk17 25 b,by simpa only [map_sub,map_pow,map_mul,map_ofNat] using congrArg (mk17 25) hb⟩

end Proofs.Beal.SeventeenEvenSampleCharacter
