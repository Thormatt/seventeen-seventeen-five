module

public import Proofs.Beal.SeventeenOcticSamples

/-! # A fifth-power test for the weighted signed conductor-17 samples -/

@[expose] public section
namespace Proofs.Beal.SeventeenSampleCharacter

open SeventeenUnitSieve Mod25 SeventeenOcticSamples SeventeenFiveCompletion
open SeventeenRamifiedParameter SeventeenTraceField

private def nilWord : Coords := ⟨0,0,0,0,0,0,0,0⟩
private def tau := shift one
private abbrev Pair := Coords × Coords
private def embed (a : Coords) : Pair := (a,nilWord)
private def gen : Pair := (nilWord,one)
private def plus (p r : Pair) : Pair := (add p.1 r.1,add p.2 r.2)
private def scalar (c : ZMod 25) (p : Pair) : Pair := (scale c p.1,scale c p.2)

/-- Multiplication in the quadratic basis 1,z, with z²=tz−1. -/
private def times (p r : Pair) : Pair :=
  let ac := mul p.1 r.1
  let bd := mul p.2 r.2
  (add ac (scale (-1) bd),add (add (mul p.1 r.2) (mul p.2 r.1)) (shift bd))

private def powBits (p : Pair) : List Bool → Pair
  | [] => embed one
  | b::bs =>
    let v := powBits p bs
    let sq := times v v
    if b then times p sq else sq

private def realPower (x : Coords) : ℕ → Coords
  | 0 => one
  | n+1 => mul x (realPower x n)

private def realSample (i : ℕ) : Coords :=
  let n := index i
  add (scale ((1+n/8:ℕ):ZMod 25) (realPower tau (n%8))) (realPower tau (n/8%8))

private def beta : Pair := (⟨8,4,22,16,3,16,2,9⟩,⟨3,21,3,9,22,9,23,16⟩)
private def dWord : Coords := ⟨5,13,9,2,16,2,19,23⟩
private def xWord : Coords := ⟨8,8,16,6,15,9,4,10⟩
private def numeratorWord : Pair := (⟨4,24,1,20,14,6,12,7⟩,⟨14,14,14,1,2,21,23,22⟩)
private def denominatorWord : Pair := (⟨7,1,10,14,10,15,12,8⟩,⟨11,11,11,24,23,4,2,3⟩)
private def witness : Pair := (⟨1,13,18,11,12,8,5,12⟩,⟨11,19,8,6,17,16,23,2⟩)
def q : ℕ := 5^16

private def signed (i : ℕ) (e : ZMod 25) : Pair :=
  let v := realSample i
  let v5 := power v [true,false,true]
  let rad := add (power (add one (mul xWord (mul v v))) [true,false,true]) (mul dWord (mul v5 v5))
  let S := add one (scale 13 (add rad (scale (-1) one)))
  plus (embed S) (scalar e (times beta (embed v5)))

private def smallPower (p : Pair) : ℕ → Pair
  | 0 => embed one
  | n+1 => times p (smallPower p n)

private def product (e : ZMod 25) : List ℕ → Pair
  | [] => embed one
  | i::is => times (smallPower (signed i e) (weight i)) (product e is)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem constants :
    times (plus (embed one) (scalar (-1) gen)) beta = scalar (16*17^4) (plus (embed one) gen) ∧
    times beta beta=embed dWord ∧
    mul (add (scale 2 one) (scale (-1) tau)) dWord =
      scale (-(2^8*17^8)) (add (scale 2 one) tau) ∧
    power (scale (-1) dWord) (5^7).bits=xWord := by decide +kernel

private theorem products :
    product (-1) (List.range 16)=numeratorWord ∧
    product 1 (List.range 16)=denominatorWord := by decide +kernel

private theorem detection :
    times (plus (times (powBits numeratorWord q.bits) denominatorWord)
      (scalar (-1) (times numeratorWord (powBits denominatorWord q.bits)))) witness =
      scalar 5 (embed one) := by decide +kernel

section Semantics
variable {D : Type*} [CommRing D] [Algebra (ZMod 25) D] (t z : D)
  (ht : traceRelation t=0) (hz : z^2=t*z-1)

private def ev (p : Pair) : D := eval t p.1+eval t p.2*z
private theorem fromReal (x : Coords) : ev t z (embed x)=eval t x := by simp [ev,embed,eval,nilWord]
private theorem evOne : eval t one=1 := by simp [eval,one]
private theorem evGen : ev t z gen=z := by simp [ev,gen,eval,one,nilWord]
private theorem evPlus (a b : Pair) : ev t z (plus a b)=ev t z a+ev t z b := by
  simp only [ev,plus,eval_add]; ring
private theorem evScalar (c : ZMod 25) (p : Pair) :
    ev t z (scalar c p)=algebraMap (ZMod 25) D c*ev t z p := by
  simp only [ev,scalar,eval_scale]; ring
include ht hz in
private theorem evTimes (a b : Pair) : ev t z (times a b)=ev t z a*ev t z b := by
  simp only [ev,times,eval_add,eval_mul t ht,eval_shift t ht,eval_scale,map_neg,map_one]
  linear_combination -eval t a.2*eval t b.2*hz
include ht hz in
private theorem evBits (a : Pair) (bs : List Bool) : ev t z (powBits a bs)=ev t z a^exponent bs := by
  induction bs with
  | nil => simp [powBits,fromReal,evOne,exponent]
  | cons b bs ih => cases b <;> simp [powBits,exponent,evTimes t z ht hz,ih,pow_add,two_mul]
include ht hz in
private theorem evSmall (a : Pair) (n : ℕ) : ev t z (smallPower a n)=ev t z a^n := by
  induction n with
  | zero => simp [smallPower,fromReal,evOne]
  | succ n ih => rw [smallPower,evTimes t z ht hz,ih,pow_succ']
include ht in
private theorem evRealPower (a : Coords) (n : ℕ) : eval t (realPower a n)=eval t a^n := by
  induction n with
  | zero => simp [realPower,evOne]
  | succ n ih => rw [realPower,eval_mul t ht,ih,pow_succ']
include ht in
private theorem evSample (i : ℕ) : eval t (realSample i)=sample t i := by
  simp [realSample,sample,eval_add,eval_scale,evRealPower t ht,tau,eval_shift t ht,evOne]

include ht hz in
private theorem evProduct (e : ZMod 25) (l : List ℕ) :
    ev t z (product e l)=(l.map (fun i => ev t z (signed i e)^weight i)).prod := by
  induction l with
  | nil => simp [product,fromReal,evOne]
  | cons i l ih => simp [product,evTimes t z ht hz,evSmall t z ht hz,ih]
end Semantics

section SignedSamples
variable {D : Type*} [CommRing D] [Algebra (ZMod 25) D] (φ : R →+* D) (z : D)
private noncomputable abbrev tr : D := φ traceLift

omit [Algebra (ZMod 25) D] in
private theorem trace_zero : traceRelation (tr φ)=0 := by
  simpa [tr,traceLift,traceRelation,map_ofNat] using congrArg (φ.comp (ι five)) trace_is_root

private theorem zero25 : (25:D)=0 := by
  have h := congrArg (algebraMap (ZMod 25) D) (show (25:ZMod 25)=0 by decide)
  simpa only [map_ofNat,map_zero] using h

/-- The chosen branch point in the quadratic algebra. -/
noncomputable def branch : D :=
  eval (φ traceLift) ⟨8,4,22,16,3,16,2,9⟩ + eval (φ traceLift) ⟨3,21,3,9,22,9,23,16⟩*z

private theorem branch_eval : ev (tr φ) z beta=branch φ z := rfl

variable (hz : z^2=φ traceLift*z-1)
include hz in
theorem branch_equations :
    (1-z)*branch φ z=16*17^4*(1+z) ∧ (branch φ z)^2=φ (curveConstant five) := by
  have ht := trace_zero φ
  obtain ⟨hb,hs,hd,_⟩ := constants
  have b := congrArg (ev (tr φ) z) hb
  have s := congrArg (ev (tr φ) z) hs
  have d := congrArg (eval (tr φ)) hd
  simp only [evTimes (tr φ) z ht hz,evPlus,evScalar,evGen,fromReal,evOne,map_neg,map_one,
    map_mul,map_pow,map_ofNat] at b s
  simp only [eval_mul _ ht,eval_add,eval_scale,tau,eval_shift _ ht,evOne,
    map_neg,map_one,map_mul,map_pow,map_ofNat,mul_one] at d
  have c := congrArg φ (constant_eq five)
  simp only [map_sub,map_mul,map_pow,map_add,map_neg,map_ofNat] at c
  change (2-tr φ)*φ (curveConstant five)= -(2^8*17^8*(2+tr φ)) at c
  have unit : IsUnit (2-tr φ) := by simpa only [map_sub,map_ofNat,tr,traceLift] using (delta_unit five).map φ
  constructor
  · simpa only [branch_eval,neg_one_mul,←sub_eq_add_neg] using b
  · rw [←branch_eval,pow_two,s]
    apply unit.mul_left_cancel
    linear_combination d-c

private theorem origin_eval : eval (tr φ) xWord=φ origin := by
  have ht := trace_zero φ
  have h := congrArg (eval (tr φ)) constants.2.2.2
  rw [eval_power _ ht,eval_scale,map_neg,map_one,show exponent ((5:ℕ)^7).bits=(5:ℕ)^7 by decide] at h
  rw [←h,origin,map_pow,map_neg]
  have d := congrArg (eval (tr φ)) constants.2.2.1
  simp only [eval_mul _ ht,eval_add,eval_scale,tau,eval_shift _ ht,evOne,
    map_neg,map_one,map_mul,map_pow,map_ofNat,mul_one] at d
  have c := congrArg φ (constant_eq five)
  simp only [map_sub,map_mul,map_pow,map_add,map_neg,map_ofNat] at c
  change (2-tr φ)*φ (curveConstant five)= -(2^8*17^8*(2+tr φ)) at c
  have unit : IsUnit (2-tr φ) := by simpa only [map_sub,map_ofNat,tr,traceLift] using (delta_unit five).map φ
  have he : eval (tr φ) dWord=φ (curveConstant five) := by
    apply unit.mul_left_cancel
    linear_combination d-c
  rw [he,neg_one_mul]

private theorem ordinate_image (T : R) :
    φ (ordinate T)=1+13*(φ (radicand T)-1) := by
  obtain ⟨a,ha⟩ := ordinate_mod_25 T
  have H := congrArg φ ha
  simp only [map_sub,map_mul,map_one,map_ofNat,zero25 (D:=D),zero_mul] at H
  linear_combination -13*H-(φ (ordinate T)-1)*zero25 (D:=D)

noncomputable def value (e : ℤ) : D :=
  ((List.range 16).map (fun i => let T := sample traceLift i
    (φ (ordinate T)+(e:D)*branch φ z*φ T^5)^weight i)).prod

include hz in
private theorem signed_product (e : ℤ) :
    ev (tr φ) z (product (e:ZMod 25) (List.range 16))=value φ z e := by
  have ht := trace_zero φ
  have eb := (branch_equations φ z hz).2
  have es := congrArg (ev (tr φ) z) constants.2.1
  simp only [evTimes (tr φ) z ht hz,fromReal] at es
  have ed : eval (tr φ) dWord=φ (curveConstant five) := by
    rw [←es,←eb,branch_eval,pow_two]
  have hs (i : ℕ) : sample (tr φ) i=φ (sample traceLift i) := by
    simp only [sample,map_natCast,map_add,map_mul,map_pow,tr]
  rw [evProduct (tr φ) z ht hz]
  unfold value
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  unfold signed
  simp only [evPlus,fromReal,evScalar,evTimes (tr φ) z ht hz,eval_add,eval_scale,
    eval_mul _ ht,eval_power _ ht,evSample (tr φ) ht,hs,evOne,origin_eval,ed,map_one,map_neg,
    map_intCast,map_ofNat,show exponent [true,false,true]=5 by rfl]
  rw [ordinate_image]
  simp only [radicand,map_add,map_pow,map_mul,map_one,branch_eval]
  ring

include hz in
/-- Any fifth root in this reduction would satisfy the given Frobenius
congruence. The exact weighted numerator and denominator fail its consequence. -/
theorem obstruction (hn : (5:D)≠0) (frobenius : ∀ a : D, (5:D) ∣ a^q-a) :
    ¬∃ y : D, value φ z (-1)=value φ z 1*y^5 := by
  have ht := trace_zero φ
  have cert := congrArg (ev (tr φ) z) detection
  simp only [evTimes (tr φ) z ht hz,evPlus,evScalar,evBits (tr φ) z ht hz,fromReal,evOne,map_neg,
    map_one,map_ofNat,show exponent q.bits=q by decide,mul_one] at cert
  have n := signed_product φ z hz (-1)
  have d := signed_product φ z hz 1
  rw [Int.cast_neg,Int.cast_one,products.1] at n
  rw [Int.cast_one,products.2] at d
  rw [n,d] at cert
  rintro ⟨y,hy⟩
  obtain ⟨u,hu⟩ := frobenius y
  have HY : y^q=y+5*u := by linear_combination hu
  have HY5 : (y^q)^5=y^5 := by
    rw [HY]
    linear_combination (y^4*u+10*y^3*u^2+50*y^2*u^3+125*y*u^4+125*u^5)*zero25 (D:=D)
  rw [hy,mul_pow,pow_right_comm y 5 q,HY5] at cert
  apply hn
  linear_combination -cert

end SignedSamples

open NumberField Polynomial

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev O17 := 𝓞 C17
noncomputable def modulus (n : ℕ) : Ideal O17 := Ideal.span {(n:O17)}
abbrev Residues := O17 ⧸ modulus 25
noncomputable abbrev mk17 (n : ℕ) := Ideal.Quotient.mk (modulus n)
private noncomputable abbrev ζ : O17 := primitive.toInteger

private theorem span_norm (n : ℕ) : (modulus n).absNorm=n^16 := by
  rw [modulus,Ideal.absNorm_span_natCast,RingOfIntegers.rank,
    IsCyclotomicExtension.Rat.finrank 17 C17,Nat.totient_prime (by decide)]

theorem killed (n : ℕ) : (n:O17 ⧸ modulus n)=0 := by
  rw [←map_natCast (mk17 n)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

noncomputable local instance residueAlgebra : Algebra (ZMod 25) Residues :=
  (ZMod.castHom (ringChar.dvd (killed 25)) Residues).toAlgebra

private theorem five_ne_zero : (5:Residues)≠0 := by
  intro h
  have hm : (5:O17) ∈ modulus 25 := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_ofNat] using h)
  have le : modulus 5 ≤ modulus 25 := (Ideal.span_singleton_le_iff_mem _).mpr hm
  have div := Ideal.absNorm_dvd_absNorm_of_le le
  rw [span_norm,span_norm] at div
  exact (by decide : ¬25^16∣5^16) div

noncomputable def reduceBase : Integers ⧸ five^2 →+* Residues :=
  Ideal.Quotient.lift (five^2) ((mk17 25).comp (algebraMap Integers O17)) (by
    intro a ha
    rw [five,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
    obtain ⟨b,rfl⟩ := ha
    simp only [RingHom.comp_apply,map_mul,map_pow,map_ofNat,show (5:Residues)^2=0 by
      rw [show (5:Residues)^2=25 by norm_num]; exact killed 25,zero_mul])

/-- Reduction from the actual completed octic base to the conductor-17 integers modulo 25. -/
noncomputable def comparison : R →+* Residues :=
  reduceBase.comp (AdicCompletion.evalₐ five 2).toRingHom

noncomputable def root17 : Residues := Ideal.Quotient.mk (modulus 25) primitive.toInteger

private theorem trace_comparison : comparison traceLift=mk17 25 (algebraMap Integers O17 integralTrace) := by
  change reduceBase ((AdicCompletion.evalₐ five 2) (AdicCompletion.of five Integers integralTrace))=_
  rw [AdicCompletion.evalₐ_of,reduceBase,Ideal.Quotient.lift_mk,RingHom.comp_apply]

private theorem quadratic : root17^2=comparison traceLift*root17-1 := by
  have h : ζ^2=algebraMap Integers O17 integralTrace*ζ-1 := by
    apply RingOfIntegers.ext
    change zeta^2=(zeta+zeta⁻¹)*zeta-1
    rw [add_mul,inv_mul_cancel₀ (primitive.ne_zero (by decide))]
    ring
  rw [trace_comparison]
  simpa only [root17,map_pow,map_mul,map_sub,map_one] using congrArg (mk17 25) h

private theorem integral_frobenius (a : O17) : (5:O17) ∣ a^q-a := by
  let k := O17 ⧸ modulus 5
  let π := mk17 5
  let : Nontrivial k := Ideal.Quotient.nontrivial_iff.mpr (fun h => by
    have e := (Ideal.absNorm_eq_one_iff.mpr h)
    rw [span_norm] at e
    contradiction)
  let : CharP k 5 := (CharP.charP_iff_prime_eq_zero (R:=k) (by decide : Nat.Prime 5)).mpr (killed 5)
  let σ := iterateFrobenius k 5 16
  have hz : (π ζ)^17=1 := by
    rw [←map_pow,primitive.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
  have fixed : σ (π ζ)=π ζ := by
    change (π ζ)^q=π ζ
    rw [show q=17*(q/17)+1 by decide,pow_succ,pow_mul,hz,one_pow,one_mul]
  obtain ⟨f,hf⟩ := primitive.integralPowerBasis.exists_eq_aeval' a
  have rep : a=aeval ζ f := by simpa only [IsPrimitiveRoot.integralPowerBasis_gen] using hf
  have all (g : ℤ[X]) : σ (π (aeval ζ g))=π (aeval ζ g) := by
    induction g using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,hf,hg]
    | monomial n b =>
      simp only [aeval_monomial,algebraMap_int_eq,Int.coe_castRingHom,map_mul,map_pow,map_intCast,fixed]
  have h : π (a^q-a)=0 := by
    rw [map_sub,map_pow,sub_eq_zero,rep]
    exact all f
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

/-- No fifth power satisfies the weighted numerator/denominator equation
for the actual sixteen signed samples in the conductor-17 integers modulo 25. -/
theorem actual_obstruction : ¬∃ y : Residues,
    value comparison root17 (-1)=value comparison root17 1*y^5 := by
  apply obstruction comparison root17 quadratic five_ne_zero
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := integral_frobenius a
  exact ⟨mk17 25 b,by simpa only [map_sub,map_pow,map_mul,map_ofNat] using congrArg (mk17 25) hb⟩

end Proofs.Beal.SeventeenSampleCharacter
