module

public import Proofs.Beal.SeventeenLocalBranchField
public import Proofs.Beal.SeventeenUnitDescent
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic.ComputeDegree

/-! # Reducing local fifth roots of global conductor-85 units -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalUnitReduction

open NumberField Polynomial SeventeenLocalFifthRoot SeventeenLocalCurveCharacter
open SeventeenLocalBranchField SeventeenConductorSupport SeventeenTraceField
noncomputable section
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev L := SeventeenLocalCurveCharacter.U
private local instance : IsCyclotomicExtension {5} H L := CyclotomicField.isCyclotomicExtension 5 H

def localZ := toField z17

theorem localZ_primitive : IsPrimitiveRoot localZ 17 := by
  have h : Function.Injective (algebraMap SeventeenSampleCharacter.O17 A) :=
    FaithfulSMul.algebraMap_injective _ _
  exact ((primitive.toInteger_isPrimitiveRoot.map_of_injective h).map_of_injective
    (IsFractionRing.injective A H)).map_of_injective (algebraMap H L).injective

def localGenerator := localZ^7 * xi^3

theorem fifth_power : localGenerator^5=localZ := by
  rw [localGenerator,mul_pow,←pow_mul,←pow_mul,show 7*5=17*2+1 by decide,
    show 3*5=5*3 by decide,pow_succ,pow_mul,pow_mul,localZ_primitive.pow_eq_one,
    xi_primitive.pow_eq_one,one_pow,one_pow,one_mul,mul_one]

theorem seventeenth_power : localGenerator^17=xi := by
  rw [localGenerator,mul_pow,←pow_mul,←pow_mul,show 7*17=17*7 by decide,
    show 3*17=5*10+1 by decide,pow_succ xi (5*10),pow_mul,pow_mul,localZ_primitive.pow_eq_one,
    xi_primitive.pow_eq_one,one_pow,one_pow,one_mul,one_mul]

theorem generator_primitive : IsPrimitiveRoot localGenerator 85 := by
  refine ⟨?_,fun n hn => ?_⟩
  · rw [show 85=5*17 by decide,pow_mul,fifth_power,localZ_primitive.pow_eq_one]
  · have h (m : ℕ) : (localGenerator^m)^n=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,hn,one_pow]
    have h17 := localZ_primitive.dvd_of_pow_eq_one n (fifth_power ▸ h 5)
    have h5 := xi_primitive.dvd_of_pow_eq_one n (seventeenth_power ▸ h 17)
    exact (show Nat.Coprime 5 17 by decide).mul_dvd_of_dvd_of_dvd h5 h17

def embedding : E →ₐ[ℚ] L :=
  (SeventeenConductorUnits.primitive85.powerBasis ℚ).lift localGenerator (by
    rw [IsPrimitiveRoot.powerBasis_gen,←SeventeenConductorUnits.primitive85.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (by decide : 0 < 85)),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact generator_primitive.isRoot_cyclotomic (by decide))

theorem embedding_gen : embedding ζ=localGenerator := by
  rw [←SeventeenConductorUnits.primitive85.powerBasis_gen ℚ]
  exact PowerBasis.lift_gen ..

theorem embedding_z : embedding z=localZ := by
  change embedding (ζ^5)=_
  rw [map_pow,embedding_gen,fifth_power]

theorem embedding_xi : embedding ξ=xi := by
  change embedding (ζ^17)=_
  rw [map_pow,embedding_gen,seventeenth_power]

private abbrev primeIdeal : Ideal A := Ideal.span {(5:A)}

private theorem prime_five : Prime (5:A) := by
  have e : p.map (algebraMap SeventeenSampleCharacter.O17 A)=primeIdeal := by
    change (Ideal.span {(5:SeventeenSampleCharacter.O17)}).map _=_
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have hm : primeIdeal.IsMaximal := e ▸ AdicCompletion.isMaximal_map_of_le p p le_rfl
    p.fg_of_isNoetherianRing
  exact (Ideal.span_singleton_prime (by norm_num)).mp hm.isPrime

private abbrev basis := xi_primitive.subOnePowerBasis H
private theorem gen_integral : IsIntegral A basis.gen := by
  rw [IsPrimitiveRoot.subOnePowerBasis_gen]
  apply IsIntegral.sub _ isIntegral_one
  apply IsIntegral.of_pow (by decide : 0 < 5)
  rw [xi_primitive.pow_eq_one]
  exact isIntegral_one

private def shifted : A[X] := X^4+C 5*X^3+C 10*X^2+C 10*X+C 5

private theorem shifted_eq : (cyclotomic 5 A).comp (X+1)=shifted := by
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_comp,pow_comp,X_comp]
  simp only [shifted,map_ofNat]
  ring

private theorem gen_minpoly : minpoly A basis.gen=shifted := by
  apply Polynomial.map_injective (algebraMap A H) (IsFractionRing.injective A H)
  rw [←minpoly.isIntegrallyClosed_eq_field_fractions' H gen_integral,
    IsPrimitiveRoot.subOnePowerBasis_gen,xi_primitive.minpoly_sub_one_eq_cyclotomic_comp
    cyclotomic_irreducible,←shifted_eq,map_comp,map_cyclotomic]
  simp

private theorem eisenstein : (minpoly A basis.gen).IsEisensteinAt primeIdeal := by
  rw [gen_minpoly]
  have mon : shifted.Monic := by unfold shifted; monicity <;> decide
  have deg : shifted.natDegree=4 := by unfold shifted; compute_degree <;> norm_num
  apply mon.isEisensteinAt_of_mem_of_notMem
  · exact ((Ideal.span_singleton_prime (by norm_num)).mpr prime_five).ne_top
  · intro n hn
    rw [deg] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [shifted,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_X_pow,coeff_X]
    all_goals exact ⟨2,by norm_num⟩
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simp only [shifted,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C_zero]
    norm_num
    rintro ⟨c,hc⟩
    apply prime_five.not_isUnit
    exact isUnit_of_dvd_one ⟨c,mul_left_cancel₀ (by norm_num : (5:A)≠0) (by linear_combination hc)⟩

abbrev order := Algebra.adjoin A ({xi-1} : Set L)

/-- Every integral element in the cyclotomic local field is an integral
polynomial in the chosen uniformizer ξ−1. -/
theorem integral_in_order {y : L} (hy : IsIntegral A y) : y ∈ order := by
  obtain ⟨f,hf⟩ := basis.exists_eq_aeval' y
  obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) f
  obtain ⟨n,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) prime_five.irreducible
  have he := congrArg (aeval basis.gen) e
  rw [aeval_map_algebraMap,←IsScalarTower.algebraMap_smul H b f,map_smul,←hf] at he
  have mem := Polynomial.aeval_mem_adjoin_singleton A basis.gen
    (p:=IsLocalization.integerNormalization (nonZeroDivisors A) f)
  rw [he,IsScalarTower.algebraMap_smul H b y,hv,mul_smul] at mem
  have unscaled := order.smul_mem mem (↑v⁻¹:A)
  rw [←mul_smul,Units.inv_mul,one_smul] at unscaled
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    prime_five gen_integral hy unscaled eisenstein

open SeventeenConductorUnits
private abbrev globalFive : Ideal O := Ideal.span {(5:O)}
private abbrev Q := O ⧸ globalFive
private abbrev red := Ideal.Quotient.mk globalFive

private def baseInGlobal : SeventeenSampleCharacter.O17 →ₐ[ℤ] O :=
  primitive.integralPowerBasis.lift (gen^5) (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (FaithfulSMul.algebraMap_injective SeventeenSampleCharacter.O17 C17)]
    change aeval (gen^5) (minpoly ℤ zeta)=0
    rw [←show cyclotomic 17 ℤ=minpoly ℤ zeta from cyclotomic_eq_minpoly primitive (by decide),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact (show IsPrimitiveRoot (gen^5) 17 from primGen.pow_div_gcd 5 (by decide)).isRoot_cyclotomic
      (by decide))

private theorem base_root : baseInGlobal rootInt=gen^5 := by
  change baseInGlobal primitive.toInteger=_
  rw [←primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private def baseResidue : k17 →+* Q :=
  Ideal.Quotient.lift p (red.comp baseInGlobal.toRingHom) (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x ∈ Ideal.span {(5:SeventeenSampleCharacter.O17)} at hx
    change baseInGlobal x ∈ Ideal.span {(5:O)}
    rw [Ideal.mem_span_singleton] at hx ⊢
    simpa only [map_ofNat] using map_dvd baseInGlobal hx)

private def coeffMap : A →+* Q := baseResidue.comp ρ

private theorem coeff_root : coeffMap z17=red (gen^5) := by
  change red (baseInGlobal rootInt)=_
  rw [base_root]

private local instance : Algebra A Q := coeffMap.toAlgebra
private abbrev qxi := red (gen^17)
private abbrev uniformizer : order :=
  ⟨xi-1,Algebra.self_mem_adjoin_singleton A _⟩

private theorem qroot : (cyclotomic 5 Q).eval qxi=0 := by
  have h := (show IsPrimitiveRoot (gen^17) 5 from primGen.pow_div_gcd 17 (by decide)).isRoot_cyclotomic
    (by decide : 0<5)
  rw [←map_cyclotomic 5 red,eval_map_apply,h.eq_zero,map_zero]

private abbrev integralBasis := Algebra.adjoin.powerBasis' (show IsIntegral A (xi-1) from gen_integral)

private def reduceOrder : order →ₐ[A] Q :=
  integralBasis.lift (qxi-1) (by
    have h : minpoly A integralBasis.gen=minpoly A basis.gen := by
      rw [←minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective order L),
        Algebra.adjoin.powerBasis'_gen]
      rfl
    rw [h,gen_minpoly,←shifted_eq,aeval_def,eval₂_eq_eval_map,map_comp,map_cyclotomic]
    simpa using qroot)

private theorem reduce_uniformizer : reduceOrder uniformizer=qxi-1 := by
  have h : integralBasis.gen=uniformizer := Algebra.adjoin.powerBasis'_gen _
  rw [←h]
  exact PowerBasis.lift_gen ..

private def ordGen : order := (algebraMap A order z17)^7*(uniformizer+1)^3

private theorem val_ordGen : (ordGen:L)=localGenerator := by
  change (algebraMap A L z17)^7*(xi-1+1)^3=_
  rw [sub_add_cancel]
  rfl

private theorem reduce_ordGen : reduceOrder ordGen=red gen := by
  simp only [ordGen,map_mul,map_pow,reduceOrder.commutes,map_add,reduce_uniformizer,map_one,
    sub_add_cancel]
  change (coeffMap z17)^7*(red (gen^17))^3=_
  rw [coeff_root,←map_pow,←map_pow,←map_mul,←pow_mul,←pow_mul,←pow_add,
    show 5*7+17*3=85+1 by decide,pow_succ,primGen.pow_eq_one,one_mul]

private def liftGlobal : O →ₐ[ℤ] order :=
  primitive85.integralPowerBasis.lift ordGen (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (FaithfulSMul.algebraMap_injective O E)]
    change aeval ordGen (minpoly ℤ ζ)=0
    rw [←show cyclotomic 85 ℤ=minpoly ℤ ζ from cyclotomic_eq_minpoly primitive85 (by decide),aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    have hp : IsPrimitiveRoot (ordGen:L) 85 := val_ordGen ▸ generator_primitive
    exact (IsPrimitiveRoot.of_map_of_injective (f:=order.val.toRingHom) hp
      (Subtype.val_injective (p:=fun x : L => x∈order))).isRoot_cyclotomic (by decide))

private theorem lift_gen : liftGlobal gen=ordGen := by
  change liftGlobal primitive85.toInteger=_
  rw [←primitive85.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private theorem val_lift (x : O) : (liftGlobal x:L)=embedding (x:E) := by
  let : Algebra ℤ L := Ring.toIntAlgebra L
  let f := order.val.toRingHom.comp liftGlobal.toRingHom
  let g := embedding.toRingHom.comp (algebraMap O E)
  have e : f.toIntAlgHom=g.toIntAlgHom := primitive85.integralPowerBasis.algHom_ext (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
    change (liftGlobal gen:L)=embedding ζ
    rw [lift_gen,val_ordGen,embedding_gen])
  exact DFunLike.congr_fun e x

private theorem reduce_lift (x : O) : reduceOrder (liftGlobal x)=red x := by
  let f := reduceOrder.toRingHom.comp liftGlobal.toRingHom
  have e : f.toIntAlgHom=red.toIntAlgHom := primitive85.integralPowerBasis.algHom_ext (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
    change reduceOrder (liftGlobal gen)=red gen
    rw [lift_gen,reduce_ordGen])
  exact DFunLike.congr_fun e x

/-- A local fifth root of a global algebraic integer yields a fifth root modulo
five in the original global ring of integers, with the same choices of roots. -/
theorem fifth_root_mod_five {x : O} {y : L} (hy : embedding (x:E)=y^5) :
    ∃ s : O, (5:O) ∣ x-s^5 := by
  have hint : IsIntegral A (liftGlobal x:L) :=
    adjoin_le_integralClosure (show IsIntegral A (xi-1) from gen_integral) (liftGlobal x).property
  rw [val_lift,hy] at hint
  let v : order := ⟨y,integral_in_order (IsIntegral.of_pow (by decide : 0<5) hint)⟩
  have eq : liftGlobal x=v^5 := Subtype.ext ((val_lift x).trans hy)
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (reduceOrder v)
  refine ⟨s,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change red (x-s^5)=0
  rw [map_sub,map_pow,hs,←reduce_lift,eq,map_pow,sub_self]

/-- An exact local fifth power passes the global polynomial derivative test
for any chosen numerator and denominator representing the integral element. -/
theorem local_fifth_derivative {a b : ℤ[X]} {x : O} {y : L}
    (present : aeval gen a=aeval gen b*x) (hy : embedding (x:E)=y^5) :
    let reduce := Polynomial.map (Int.castRingHom (ZMod 5))
    (cyclotomic 17 (ZMod 5))^3 ∣ derivative (reduce a)*reduce b - derivative (reduce b)*reduce a := by
  obtain ⟨s,hs⟩ := fifth_root_mod_five hy
  apply SeventeenUnitDescent.integral_fifth_derivative (s:=s)
  rw [present,←mul_sub]
  exact dvd_mul_of_dvd_right hs _

end
end Proofs.Beal.SeventeenLocalUnitReduction
