module

public import Proofs.Beal.SeventeenStickelberger
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum.Prime

/-! # Integral units and their fifth-power characters at the split prime 1361 -/

@[expose] public section
namespace Proofs.Beal.SeventeenConductorUnits

open NumberField Polynomial SeventeenConductorSupport
open scoped BigOperators Matrix

abbrev U := Oˣ
abbrev F := ZMod 1361
abbrev V := Fin 32 → ZMod 5
private instance : Fact (Nat.Prime 1361) := ⟨by norm_num⟩

theorem primitive85 : IsPrimitiveRoot ζ 85 := IsCyclotomicExtension.zeta_spec 85 ℚ E
noncomputable def gen : O := primitive85.toInteger
theorem primGen : IsPrimitiveRoot gen 85 := by
  exact (show IsPrimitiveRoot (algebraMap O E gen) 85 from primitive85).of_map_of_injective
    (RingOfIntegers.coe_injective (K:=E))

theorem no_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k ≠ 85 := by
  intro H
  have hp5 : 5 ∣ p := (by decide : Nat.Prime 5).dvd_of_dvd_pow
    (show 5 ∣ p^k from H ▸ (by decide : 5 ∣ 85))
  have hp17 : 17 ∣ p := (by decide : Nat.Prime 17).dvd_of_dvd_pow
    (show 17 ∣ p^k from H ▸ (by decide : 17 ∣ 85))
  have h := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hp5
  omega

noncomputable def factorUnit (k : ℕ) (hk : k.Coprime 85) : U :=
  (show IsUnit (1-gen^k) by
    apply isUnit_iff_dvd_one.mpr
    have hz := (isRoot_cyclotomic_iff_charZero (by decide : 0<85)).mpr (primGen.pow_of_coprime k hk)
    simpa only [eval_one_cyclotomic_not_prime_pow no_prime_power,hz.eq_zero,sub_zero]
      using sub_dvd_eval_sub (1:O) (gen^k) (cyclotomic 85 O)).unit

def posExp (i : Fin 16) : ℕ := 5*(i.val%8+1)+17*(i.val/8+1)
def negExp (i : Fin 16) : ℕ := 5*(17-(i.val%8+1))+17*(i.val/8+1)
theorem posCoprime : ∀ i, (posExp i).Coprime 85 := by decide
theorem negCoprime : ∀ i, (negExp i).Coprime 85 := by decide

noncomputable def minusUnit (i : Fin 16) : U :=
  factorUnit (posExp i) (posCoprime i) / factorUnit (negExp i) (negCoprime i)

/-- The units used in the local character test, in the same choice of roots
as the global descent. -/
theorem minus_value (i : Fin 16) :
    (((minusUnit i : U) : O) : E) =
      (1-z^(i.val%8+1)*ξ^(i.val/8+1)) / (1-(z^(i.val%8+1))⁻¹*ξ^(i.val/8+1)) := by
  let m := i.val%8+1
  let n := i.val/8+1
  have hm : m ≤ 17 := by dsimp [m]; omega
  have hz : z^(17-m) = (z^m)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero m (primitive_z.ne_zero (by decide)))).mp
    rw [←pow_add,Nat.sub_add_cancel hm,primitive_z.pow_eq_one]
  let embed := Units.map (algebraMap O E).toMonoidHom
  change (embed (factorUnit (posExp i) _ / factorUnit (negExp i) _) : E) = _
  rw [_root_.map_div,Units.val_div_eq_div_val]
  change (algebraMap O E (factorUnit (posExp i) _ : O)) /
    (algebraMap O E (factorUnit (negExp i) _ : O)) = _
  simp only [factorUnit,IsUnit.unit_spec,map_sub,map_one,map_pow]
  change (1-ζ^(5*m+17*n))/(1-ζ^(5*(17-m)+17*n)) = _
  conv_lhs => simp only [pow_add,pow_mul]
  change (1-z^m*ξ^n)/(1-z^(17-m)*ξ^n) = _
  rw [hz]

noncomputable def plusUnit (i : Fin 16) : U :=
  factorUnit (posExp i) (posCoprime i) * factorUnit (negExp i) (negCoprime i)

noncomputable def fifthRoot : U := (primGen.isUnit (by decide)).unit^17

def index (i : Fin 32) : Fin 16 := ⟨(i.val-1)%16,Nat.mod_lt _ (by decide)⟩

/-- One torsion unit, sixteen ratios inverted by j, and fifteen fixed products. -/
noncomputable def basisUnit (i : Fin 32) : U :=
  if i=0 then fifthRoot else if i.val≤16 then minusUnit (index i) else plusUnit (index i)

private def embedding (r : Fin 32) : ℕ :=
  #[1,6,3,4,2,7,8,9,11,12,13,14,18,19,23,24,29,16,21,27,26,28,22,31,32,33,37,36,38,39,41,42][r.val]!

private def redRoot (r : Fin 32) : F := (1013:F)^embedding r
private theorem redPrimitive (r : Fin 32) : IsPrimitiveRoot (redRoot r) 85 := by
  have H : ∀ i : Fin 32, (redRoot i)^85=1 ∧
      ∀ n : Fin 85, (redRoot i)^n.val=1 → n.val=0 := by decide +kernel
  refine ⟨(H r).1,fun k hk => Nat.dvd_of_mod_eq_zero ?_⟩
  apply (H r).2 ⟨k%85,Nat.mod_lt _ (by decide)⟩
  change (redRoot r)^(k%85)=1
  conv at hk => lhs; rw [← Nat.mod_add_div k 85,pow_add,pow_mul,(H r).1,one_pow,mul_one]
  exact hk

set_option backward.isDefEq.respectTransparency false in
private noncomputable def reduceAt (r : Fin 32) : O →ₐ[ℤ] F :=
  primitive85.integralPowerBasis.lift (redRoot r) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (FaithfulSMul.algebraMap_injective O E)]
    change aeval (redRoot r) (minpoly ℤ ζ)=0
    rw [← show cyclotomic 85 ℤ = minpoly ℤ ζ from cyclotomic_eq_minpoly primitive85 (by decide),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact (redPrimitive r).isRoot_cyclotomic (by decide))

private theorem reduce_gen (r : Fin 32) : reduceAt r gen = redRoot r := by
  change reduceAt r primitive85.toInteger = _
  rw [←primitive85.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..


private noncomputable def redUnits (r : Fin 32) : U →* Fˣ :=
  Units.map (reduceAt r).toRingHom.toMonoidHom

private def numerator (r i : Fin 32) : F := 1-(redRoot r)^posExp (index i)
private def denominator (r i : Fin 32) : F := 1-(redRoot r)^negExp (index i)

private def residue (r i : Fin 32) : F :=
  if i=0 then (redRoot r)^17 else if i.val≤16 then numerator r i / denominator r i
  else numerator r i * denominator r i

private theorem red_factor (r : Fin 32) (k : ℕ) (hk : k.Coprime 85) :
    (redUnits r (factorUnit k hk) : F) = 1-(redRoot r)^k := by
  change reduceAt r (factorUnit k hk : O) = _
  simp only [factorUnit,IsUnit.unit_spec,map_sub,map_one,map_pow,reduce_gen]

private theorem red_basis (r i : Fin 32) : (redUnits r (basisUnit i) : F) = residue r i := by
  unfold basisUnit residue numerator denominator
  split
  · change reduceAt r (fifthRoot : O) = _
    simp only [fifthRoot,Units.val_pow_eq_pow_val,IsUnit.unit_spec,map_pow,reduce_gen]
  · split
    · simp only [minusUnit,_root_.map_div,Units.val_div_eq_div_val,red_factor]
    · simp only [plusUnit,map_mul,Units.val_mul,red_factor]

private def mu : F := (1013:F)^17
private def logChar (x : F) : ZMod 5 :=
  let y := x^272
  if y=1 then 0 else if y=mu then 1 else if y=mu^2 then 2 else if y=mu^3 then 3 else 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem logChar_spec : ∀ x : F, x≠0 → mu^(logChar x).val=x^272 := by decide +kernel

private theorem logChar_mul {x y : F} (hx : x≠0) (hy : y≠0) :
    logChar (x*y) = logChar x + logChar y := by
  have hinj : ∀ a b : ZMod 5, mu^a.val=mu^b.val → a=b := by decide
  have hadd : ∀ a b : ZMod 5, mu^(a+b).val = mu^a.val * mu^b.val := by decide
  apply hinj
  rw [logChar_spec _ (mul_ne_zero hx hy),hadd,logChar_spec _ hx,logChar_spec _ hy,mul_pow]

private noncomputable def measurements : Additive U →+ V where
  toFun u r := logChar (redUnits r u.toMul)
  map_zero' := by funext r; change logChar (redUnits r 1 : F) = 0; rw [map_one]; decide
  map_add' u v := by
    funext r
    change logChar (redUnits r (u.toMul*v.toMul) : F) = _
    rw [map_mul,Units.val_mul,logChar_mul (Units.ne_zero _) (Units.ne_zero _)]
    rfl

private def columnsAtPlaces (r : Fin 32) : ℕ :=
  #[17739348224826967518067, 22673324983104609884132, 14314091898307099583271, 5046570884124217676988,
    4752757060827614810034, 11467992708675921428359, 18880277253273654860571, 11399928289759358224308,
    22673324982753839822772, 8806864826461094015164, 8414162203560347286531, 14240196751604691306798,
    20416144222541238212491, 11225414522145800328068, 6302134045609035927951, 5650549682981170147858,
    3062926426020992849778, 17739348225375974360837, 21538517558144153904417, 11467992708690106400549,
    922311001807108670222, 6302134046164902060301, 8806864826897353738744, 8231676506795223240857,
    4752757060578940365124, 20416144222925375478911, 19948682399978117701759, 740301259447278207087,
    8414162203826187967371, 3062926426037417794728, 23068144477669767840422, 1380505538665126862084][r.val]!

private def leftInverse (r : Fin 32) : ℕ :=
  #[1273200109308541416232, 574193531904921769347, 21805606787238844812854, 15691758673609731861574,
    7424161050480520283192, 12478390289240837945901, 17607760681018668440439, 19793560808950902418015,
    5643541344584811783589, 1827344717344278181931, 18247106788387078400501, 16888027953048733296755,
    11773339832341284247083, 20210029834071208347279, 8926828328623805640170, 22941666178492878542757,
    16961713590332537085614, 21062371576473103036242, 18689917393510174521306, 3607434113268960395390,
    1053967884095881176550, 18178011468956417632372, 16582209982232719111702, 2205418783802685312648,
    2266509017570951881784, 436538722557338677064, 6456471553695000485434, 22516006018966548503274,
    22067195862385278119730, 4214917400037245865224, 2970785904051166641330, 5615383024638042447218][r.val]!

private def unpack (data : Fin 32 → ℕ) : Matrix (Fin 32) (Fin 32) (ZMod 5) :=
  fun r c => ((data r / 5^c.val) % 5 : ℕ)

private instance columnDecidable : DecidablePred (fun r : Fin 32 => ∀ i : Fin 32,
    logChar (residue r i) = unpack columnsAtPlaces r i) := fun _ => inferInstance

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem column_values : ∀ r i : Fin 32,
    logChar (residue r i) = unpack columnsAtPlaces r i := by decide +kernel

private instance inverseDecidable : DecidablePred (fun r : Fin 32 => ∀ i : Fin 32,
    (unpack leftInverse * unpack columnsAtPlaces) r i =
    (1 : Matrix (Fin 32) (Fin 32) (ZMod 5)) r i) := fun _ => inferInstance

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem inverse_entries : ∀ r i : Fin 32, (unpack leftInverse * unpack columnsAtPlaces) r i =
    (1 : Matrix (Fin 32) (Fin 32) (ZMod 5)) r i := by decide +kernel

private theorem inverse_check : unpack leftInverse * unpack columnsAtPlaces = 1 :=
  Matrix.ext inverse_entries

/-- The product represented by a vector of exponents modulo five. -/
noncomputable def word (e : V) : U := ∏ i, basisUnit i ^ (e i).val

private theorem word_values (e : V) :
    measurements (Additive.ofMul (word e)) = unpack columnsAtPlaces *ᵥ e := by
  funext r
  simp only [word,ofMul_prod,ofMul_pow,map_sum,map_nsmul,
    Finset.sum_apply,Pi.smul_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (e i).val • logChar (redUnits r (basisUnit i)) = _
  rw [red_basis,column_values,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

private noncomputable def fifthPowers := (powMonoidHom 5 : U →* U).range
private abbrev Q := U ⧸ fifthPowers
private noncomputable abbrev cls := QuotientGroup.mk' fifthPowers

private theorem class_word_injective : Function.Injective (fun e => cls (word e)) := by
  intro e f he
  change cls (word e) = cls (word f) at he
  have hz : cls (word e / word f)=1 := by rw [_root_.map_div,he,div_self']
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp hz
  change w^5 = word e / word f at hw
  have H := congrArg (fun u => measurements (Additive.ofMul u)) hw
  simp only [ofMul_pow,ofMul_div,map_nsmul,map_sub,word_values] at H
  have hzero (v : V) : 5 • v = 0 := by
    ext i
    simp only [Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply]
    change (5 : ZMod 5) * v i = 0
    rw [show (5 : ZMod 5)=0 by decide,zero_mul]
  rw [hzero,eq_comm,sub_eq_zero] at H
  have H' := congrArg (fun v : V => unpack leftInverse *ᵥ v) H
  simpa only [Matrix.mulVec_mulVec,inverse_check,Matrix.one_mulVec] using H'


/-- Reduction at the prime 1361 distinguishes all exponent vectors modulo five. -/
theorem independent {e f : V} {u : U} (hu : word e / word f = u^5) : e=f := by
  apply class_word_injective
  change cls (word e) = cls (word f)
  apply div_eq_one.mp
  have hr := (_root_.map_div cls (word e) (word f)).symm
  exact hr.trans ((QuotientGroup.eq_one_iff _).mpr ⟨u,hu.symm⟩)

theorem unit_rank : NumberField.Units.rank E = 31 := by
  have deg : Module.finrank ℚ E = 64 := (IsCyclotomicExtension.Rat.finrank 85 E).trans (by decide)
  have real := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2 < 85)
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank E
  rw [real,deg] at sig
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,real]
  omega

private theorem cls_fifth (u : U) : (cls u)^5=1 := by
  rw [←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

private theorem reduce_zpow {A : Type*} [CommGroup A] (a : A) (ha : a^5=1) (m : ℤ) :
    a^m = a^((m : ZMod 5).val) := by
  have h5 : a^(5 : ℤ)=1 := by exact_mod_cast ha
  calc
    a^m = a^(m%5 + 5*(m/5)) :=
      congrArg (fun k : ℤ => a^k) (Int.emod_add_mul_ediv m 5).symm
    _ = a^(m%5) := by rw [zpow_add,zpow_mul a 5 (m/5),h5,one_zpow,mul_one]
    _ = _ := by rw [←zpow_natCast,ZMod.val_intCast]; congr 1

private theorem exp_reduce (u : U) (m : ℤ) : (cls u)^m = (cls u)^((m : ZMod 5).val) :=
  reduce_zpow (A:=Q) (cls u) (cls_fifth u) m

private abbrev Coordinates := ZMod 5 × (Fin (NumberField.Units.rank E) → ZMod 5)

/-- A generator of the cyclic torsion units and the 31 Dirichlet generators
give an upper bound on the number of fifth-power classes. -/
private theorem bounded : ∃ f : Coordinates → Q, Function.Surjective f := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion E)
  refine ⟨fun c => (cls (g : U))^c.1.val *
    ∏ i, (cls (NumberField.Units.fundSystem E i))^(c.2 i).val,?_⟩
  intro q
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective fifthPowers q
  obtain ⟨⟨t,m⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod E u
  obtain ⟨k,hk⟩ := hg t
  refine ⟨((k : ZMod 5),fun i => (m i : ZMod 5)),?_⟩
  change _ = cls u
  rw [hu]
  change _ = cls ((t:U) * ∏ i, NumberField.Units.fundSystem E i ^ m i)
  rw [←hk,Subgroup.coe_zpow,map_mul,map_zpow,map_prod]
  simp only [map_zpow,exp_reduce]

/-- Every integral unit of the conductor-85 field is an explicit word in the
32 displayed units, modulo fifth powers of integral units. -/
theorem representatives (u : U) : ∃ (e : V) (w : U), u = word e * w^5 := by
  classical
  obtain ⟨f,hf⟩ := bounded
  let : Finite Q := Finite.of_surjective f hf
  let : Fintype Q := Fintype.ofFinite Q
  have size : Fintype.card Coordinates = Fintype.card V := by
    simp [Coordinates,V,unit_rank]
  have surj : Function.Surjective (fun e => cls (word e)) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨class_word_injective,?_⟩).surjective
    exact le_antisymm (Fintype.card_le_of_injective _ class_word_injective)
      ((Fintype.card_le_of_surjective f hf).trans_eq size)
  obtain ⟨e,he⟩ := surj (cls u)
  change cls (word e)=cls u at he
  have hn : cls (u/word e)=1 := by rw [_root_.map_div,he,div_self']
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp hn
  change w^5 = u/word e at hw
  exact ⟨e,w,(div_eq_iff_eq_mul.mp hw.symm).trans (mul_comm ..)⟩

noncomputable def conjugateUnit : U ≃* U := Units.mapEquiv jO.toMulEquiv

private theorem j_gen' : jO gen = gen^16 := Subtype.ext j_zeta

private theorem exp_period (k : ℕ) : gen^k = gen^(k%85) := by
  conv_lhs => rw [← Nat.mod_add_div k 85,pow_add,pow_mul,primGen.pow_eq_one,one_pow,mul_one]

private theorem conjugate_factor {k n : ℕ} (hk : k.Coprime 85) (hn : n.Coprime 85)
    (hc : 16*k%85=n%85) : conjugateUnit (factorUnit k hk) = factorUnit n hn := by
  apply Units.ext
  change jO (factorUnit k hk : O) = _
  simp only [factorUnit,IsUnit.unit_spec,map_sub,map_one,map_pow,j_gen',←pow_mul]
  rw [exp_period (16*k),hc,←exp_period n]

private theorem conjugate_exponents : ∀ i : Fin 16,
    16*posExp i%85=negExp i%85 ∧ 16*negExp i%85=posExp i%85 := by decide

theorem conjugate_minus (i : Fin 16) : conjugateUnit (minusUnit i) = (minusUnit i)⁻¹ := by
  unfold minusUnit
  rw [_root_.map_div,conjugate_factor _ _ (conjugate_exponents i).1,conjugate_factor _ _ (conjugate_exponents i).2,inv_div]

theorem conjugate_plus (i : Fin 16) : conjugateUnit (plusUnit i) = plusUnit i := by
  unfold plusUnit
  rw [map_mul,conjugate_factor _ _ (conjugate_exponents i).1,conjugate_factor _ _ (conjugate_exponents i).2,mul_comm]

theorem conjugate_fifthRoot : conjugateUnit fifthRoot = fifthRoot := by
  apply Units.ext
  change jO (fifthRoot : O) = _
  simp only [fifthRoot,Units.val_pow_eq_pow_val,IsUnit.unit_spec,map_pow,j_gen',←pow_mul]
  exact exp_period (16*17)

noncomputable def negativeUnits : Subgroup U := Subgroup.closure (Set.range minusUnit)
private noncomputable def relativeUnit : U →* U := MonoidHom.id U / conjugateUnit.toMonoidHom

private theorem relative_word (e : V) : relativeUnit (word e) ∈ negativeUnits := by
  have H (i : Fin 32) : relativeUnit (basisUnit i) ∈ negativeUnits := by
    change basisUnit i / conjugateUnit (basisUnit i) ∈ negativeUnits
    unfold basisUnit
    split
    · rw [conjugate_fifthRoot,div_self']
      exact negativeUnits.one_mem
    · split
      · rw [conjugate_minus,div_inv_eq_mul]
        have hm : minusUnit (index i) ∈ negativeUnits := Subgroup.subset_closure ⟨_,rfl⟩
        exact negativeUnits.mul_mem hm hm
      · rw [conjugate_plus,div_self']
        exact negativeUnits.one_mem
  rw [word,map_prod]
  apply Subgroup.prod_mem
  intro i _
  rw [map_pow]
  exact negativeUnits.pow_mem (H i) _

/-- Any field class with j(x)=1/x that has an integral-unit representative
has one in the subgroup generated by the sixteen specified ratios. -/
theorem negative_representative {x : E} (hj : j x = x⁻¹)
    (hx : ∃ (ε : Oˣ) (y : E), x=(ε:O) • y^5) :
    ∃ (η : U) (w : E), η∈negativeUnits ∧ x=(η:O) • w^5 := by
  by_cases h0 : x=0
  · exact ⟨1,0,negativeUnits.one_mem,by simp [h0]⟩
  obtain ⟨ε,y,hy⟩ := hx
  obtain ⟨e,u,hu⟩ := representatives ε
  let v := word e
  let b := (u : O) • y
  have he : x = ((v : O) : E)*b^5 := by
    rw [hy,hu]
    simp only [Algebra.smul_def,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,b,v,mul_pow]
    ring
  have hrat : x^2 = (((relativeUnit v : U) : O) : E)*(b/j b)^5 := by
    calc
      x^2 = x/(j x) := by rw [hj,div_inv_eq_mul,pow_two]
      _ = (((v : O) : E)*b^5) / (j ((v : O) : E)*(j b)^5) := by conv_lhs => rw [he,map_mul,map_pow]
      _ = _ := by
        have HV : (((relativeUnit v : U) : O) : E) = ((v : O) : E)/j ((v : O) : E) := by
          let embed := Units.map (algebraMap O E).toMonoidHom
          change (embed (v/conjugateUnit v) : E) = (embed v : E)/(embed (conjugateUnit v) : E)
          rw [_root_.map_div,Units.val_div_eq_div_val]
        rw [HV,div_pow]
        group
  refine ⟨(relativeUnit v)^3,(b/j b)^3/x,negativeUnits.pow_mem (relative_word e) 3,?_⟩
  let a : E := ((relativeUnit v : U) : O)
  let k := b/j b
  have hc : x^6=a^3*k^15 := by
    have H := congrArg (fun z : E => z^3) hrat
    change (x^2)^3 = (a*k^5)^3 at H
    simpa only [mul_pow,←pow_mul] using H
  simp only [Algebra.smul_def,Units.val_pow_eq_pow_val,map_pow]
  change x = a^3*(k^3/x)^5
  rw [div_pow,←pow_mul,←mul_div_assoc,←hc]
  exact (eq_div_iff (pow_ne_zero 5 h0)).mpr (by ring)

/-- The actual descent values on all three twists have a representative in
the subgroup generated by the sixteen ratios, under the classical ideal relations. -/
theorem descent_negative_unit (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (t : Twist) {u v : E[X]}
    (hu : u.Monic) (hd : u.natDegree ≤ 2) (ju : u.map j.toRingHom=u)
    (jv : v.map j.toRingHom=v) (h : u ∣ X^5+C ((branch t)^2)-v^2) :
    ∃ (η : U) (w : E), η ∈ negativeUnits ∧
      SeventeenKummerEvaluation.value u v (branch t) /
      SeventeenKummerEvaluation.value u v (-branch t) = (η:O) • w^5 :=
  negative_representative (SeventeenDescentIdeal.conjugate_ratio t ju jv)
    (SeventeenStickelberger.unit_representative hS hR t hu hd ju jv h)

end Proofs.Beal.SeventeenConductorUnits
