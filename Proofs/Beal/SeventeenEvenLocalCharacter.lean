module

public import Proofs.Beal.SeventeenEvenSampleCharacter
public import Proofs.Beal.SeventeenLocalCurveCharacter
import all Proofs.Beal.SeventeenLocalFifthRoot
import Mathlib.Tactic

/-! # The even-curve sample class in the completed descent field -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenLocalCharacter

open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenOcticSamples
open SeventeenEvenEndpoint SeventeenEvenDiskDifference SeventeenEvenSampleCharacter
open SeventeenSampleCharacter SeventeenLocalFifthRoot SeventeenLocalDivisionPoint
open Polynomial
noncomputable section

local instance : Field (κ five) := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem quadratic : z17^2=inclusion traceLift*z17-1 := by
  have h : rootInt^2=algebraMap Integers O17 SeventeenTraceField.integralTrace*rootInt-1 := by
    apply NumberField.RingOfIntegers.ext
    change SeventeenTraceField.zeta^2=
      (SeventeenTraceField.zeta+SeventeenTraceField.zeta⁻¹)*SeventeenTraceField.zeta-1
    rw [add_mul,inv_mul_cancel₀ (SeventeenTraceField.primitive.ne_zero (by decide))]
    ring
  rw [traceLift,SeventeenLocalCurveCharacter.inclusion_of]
  exact (by simpa only [z17,map_sub,map_mul,map_pow,map_one] using congrArg (algebraMap O17 A) h)

def branchA := evenBranch inclusion z17

theorem branch_square : branchA^2=inclusion evenConstant :=
  (SeventeenEvenSampleCharacter.branch_equations inclusion z17 quadratic).2

def factorValue (positive : Bool) (v : R) : A :=
  let s : ℤ := if positive then 1 else -1
  inclusion (evenOrdinate v)+(s:A)*branchA*inclusion v^5

theorem factors_product (v : R) :
    factorValue false v * factorValue true v = inclusion (1+center*v^2)^5 := by
  have h := congrArg inclusion (SeventeenEvenSampleCharacter.ordinate_spec v).1
  simp only [evenRadicand,map_add,map_mul,map_pow,map_one,←branch_square] at h
  simp only [factorValue,Bool.false_eq_true,ite_false,ite_true,Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,
    map_add,map_pow,map_mul,map_one]
  linear_combination h

/-- The center is a nonsquare and -1 is a square, so the right side of the
factorization is a unit for every integral parameter, including zero. -/
theorem factor_unit (positive : Bool) (v : R) : IsUnit (factorValue positive v) := by
  have nz : residue (1+center*v^2)≠0 := by
    intro h
    simp only [map_add,map_one,map_mul,map_pow] at h
    have main : residue center*(residue v)^2= -1 := by linear_combination h
    have nv : residue v≠0 := by
      intro e
      rw [e,zero_pow (by decide),mul_zero,add_zero] at h
      exact one_ne_zero h
    have order : (residue v)^390624=1 := by
      apply mul_right_cancel₀ nv
      rw [←pow_succ,one_mul]
      exact frobenius_eight _
    have p := congrArg (fun u : κ five => u^195312) main
    simp only [mul_pow,←pow_mul,show 2*195312=390624 by decide,SeventeenEvenSamples.center_character,
      order,mul_one,show (-1:κ five)^195312=1 by norm_num] at p
    have bad : (2:κ five)=0 := by linear_combination -p
    exact (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff _ 5 2).mp bad)
  have pair := ((residue_unit nz).map inclusion).pow 5
  rw [←factors_product] at pair
  cases positive
  · exact ((Commute.all _ _).isUnit_mul_iff.mp pair).1
  · exact ((Commute.all _ _).isUnit_mul_iff.mp pair).2

def factor (positive : Bool) (v : R) : Aˣ := (factor_unit positive v).unit

def total (positive : Bool) : Aˣ :=
  ∏ i : Fin 16, factor positive (sample traceLift i)^SeventeenEvenSamples.weight i

private theorem reduction (positive : Bool) :
    reduce25 (total positive : A)=evenValue comparison root17 (if positive then 1 else -1) := by
  have rb : reduce25 branchA=evenBranch comparison root17 := by
    simp only [branchA,evenBranch,map_mul,map_sub,map_ofNat,reduce_inclusion,reduction_z]
  have rf (v : R) : reduce25 (factor positive v:A)=comparison (evenOrdinate v)+
      ((if positive then 1 else -1 : ℤ):Residues)*evenBranch comparison root17*comparison v^5 := by
    rw [factor,IsUnit.unit_spec,factorValue]
    simp only [map_add,map_mul,map_intCast,map_pow,reduce_inclusion,rb]
  unfold total evenValue
  rw [Units.coe_prod,map_prod]
  simp only [Units.val_pow_eq_pow_val,map_pow,rf]
  rw [←List.prod_ofFn]
  rfl

def quotient : H := algebraMap A H (total false:A)/algebraMap A H (total true:A)

private theorem quotient_ne : quotient≠0 :=
  div_ne_zero (((total false).isUnit.map (algebraMap A H)).ne_zero)
    (((total true).isUnit.map (algebraMap A H)).ne_zero)

theorem unramified : ¬∃ y : H, quotient=y^5 := by
  rintro ⟨y,hy⟩
  let u := total false/total true
  have yu : y^5=algebraMap A H (u:A) := by
    rw [←hy]
    change _=algebraMap A H ((total false:A)*(↑(total true)⁻¹:A))
    rw [map_mul]
    apply (div_eq_iff (((total true).isUnit.map (algebraMap A H)).ne_zero)).mpr
    rw [mul_assoc,←map_mul,Units.inv_mul,map_one,mul_one]
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=A) (K:=H)
    (by decide : 0<5) (yu ▸ isIntegral_algebraMap (x:=(u:A)))
  have eq : (total false:A)=(total true:A)*b^5 := by
    apply IsFractionRing.injective A H
    rw [map_mul,map_pow,hb]
    exact ((div_eq_iff (((total true).isUnit.map (algebraMap A H)).ne_zero)).mp hy).trans (mul_comm _ _)
  apply SeventeenEvenSampleCharacter.actual_obstruction
  refine ⟨reduce25 b,?_⟩
  simpa only [map_mul,map_pow,reduction,Bool.false_eq_true,ite_false,ite_true] using congrArg reduce25 eq

private theorem coprime_degree :
    (Module.finrank H E).Coprime 5 := by
  let L := E
  let : IsCyclotomicExtension {5} H L := CyclotomicField.isCyclotomicExtension 5 H
  let : FiniteDimensional H L := IsCyclotomicExtension.finiteDimensional {5} H L
  let ξ := IsCyclotomicExtension.zeta 5 H L
  have hx := IsCyclotomicExtension.zeta_spec 5 H L
  have hroot : (aeval ξ) (cyclotomic 5 H)=0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hx.isRoot_cyclotomic (by decide)
  have dim : Module.finrank H L ≤ 4 := by
    rw [(hx.powerBasis H).finrank,IsPrimitiveRoot.powerBasis_dim]
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd H ξ hroot) (cyclotomic_ne_zero 5 H)
    simpa only [natDegree_cyclotomic,show (5:ℕ).totient=4 by decide] using h
  have pos : 0<Module.finrank H L := Module.finrank_pos
  apply Nat.coprime_comm.mp
  apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd pos h
  omega

theorem cyclotomic (s : ℕ) (hs : ¬5∣s) : ¬∃ y : E, (algebraMap H E quotient)^s=y^5 := by
  rintro ⟨y,hy⟩
  have h := congrArg (Algebra.norm H) hy
  rw [map_pow,map_pow,Algebra.norm_algebraMap,←pow_mul] at h
  have cop := Nat.coprime_comm.mp ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hs)
  exact unramified (remove_coprime_power _ quotient_ne (coprime_degree.mul_left cop) h)

def signedClass (i : Fin 16) : Classes := Additive.ofMul (signedClassMap
  (factor false (sample traceLift i)/factor true (sample traceLift i)))

theorem signed_nonzero (s : ℕ) (hs : ¬5∣s) :
    s • (∑ i : Fin 16, SeventeenEvenSamples.weight i • signedClass i) ≠ 0 := by
  intro h
  have he := congrArg Additive.toMul h
  simp only [toMul_nsmul,toMul_sum,signedClass,toMul_ofMul,toMul_zero,←map_pow,←map_prod,
    div_pow,Finset.prod_div_distrib] at he
  rw [←div_pow] at he
  change (QuotientGroup.mk' fifthPowers) (embedUnits ((total false/total true)^s))=1 at he
  obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp he
  change y^5=embedUnits ((total false/total true)^s) at hy
  have value (u : Aˣ) : (embedUnits u : E)=algebraMap H E (algebraMap A H (u:A)) := rfl
  have hv := congrArg (fun x : Eˣ => (x:E)) hy.symm
  simp only [map_pow,_root_.map_div,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,value] at hv
  exact cyclotomic s hs ⟨(y:E),by simpa only [quotient,map_div₀] using hv⟩

/-- The negative factor represents the ordinary evaluation Y−β: its numerator
also contains the fifth power of the disk parameter. -/
def ordinary (v : R) : Classes := Additive.ofMul (signedClassMap (factor false v))

/-- On an affine signed point the ordinary class is precisely the class of
its ordinate minus the branch root in the descent field. -/
theorem ordinary_affine {X Y T : R} (point : Signed X Y T) (curve : Y^2=X^5+evenConstant) :
    ∃ u : Eˣ, (u:E)=SeventeenLocalCurveCharacter.diskMap Y-SeventeenLocalCurveCharacter.toField branchA ∧
      ordinary T=Additive.ofMul ((QuotientGroup.mk' fifthPowers) u) := by
  let f := SeventeenLocalCurveCharacter.diskMap
  let g := SeventeenLocalCurveCharacter.toField
  have nt : T≠0 := by
    intro e
    have h := point.square
    rw [e,zero_pow (by decide),mul_zero] at h
    exact zero_ne_one h
  have ft : f T≠0 := fun h => nt (SeventeenLocalCurveCharacter.diskMap_injective (h.trans (map_zero f).symm))
  let t := Units.mk0 (f T) ft
  let u := embedUnits (factor false T)/t^5
  have value : (embedUnits (factor false T):E)=f T^5*(f Y-g branchA) := by
    change g ((factor false T):A)=_
    rw [factor,IsUnit.unit_spec,factorValue]
    simp only [Bool.false_eq_true,ite_false,map_add,map_mul,map_neg,map_pow,Int.cast_neg,Int.cast_one,
      neg_one_mul,←signed_ordinate point curve]
    change f Y*f T^5+ -(g branchA)*f T^5=_
    ring
  have hu : embedUnits (factor false T)=u*t^5 := (div_mul_cancel (embedUnits (factor false T)) (t^5)).symm
  refine ⟨u,?_,?_⟩
  · have he := congrArg (fun a : Eˣ => (a:E)) hu
    change (embedUnits (factor false T):E)=(u:E)*(f T)^5 at he
    exact mul_right_cancel₀ (pow_ne_zero 5 ft) (he.symm.trans (value.trans (mul_comm _ _)))
  · change Additive.ofMul ((QuotientGroup.mk' fifthPowers) (embedUnits (factor false T)))=_
    rw [hu,map_mul,map_pow]
    have trivial : ((QuotientGroup.mk' fifthPowers) t)^5=1 := by
      rw [←map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
    have remove {M : Type} [CommGroup M] (a b : M) (h : b^5=1) :
        Additive.ofMul (a*b^5)=Additive.ofMul a := by rw [h,mul_one]
    exact remove (M:=Eˣ ⧸ fifthPowers) _ _ trivial

theorem signed_double (i : Fin 16) : signedClass i=2 • ordinary (sample traceLift i) := by
  let v := sample traceLift i
  let cl (u : Aˣ) : Classes := Additive.ofMul (signedClassMap u)
  have up : IsUnit (inclusion (1+center*v^2)) := by
    apply (isUnit_pow_iff (by decide : 5 ≠ 0)).mp
    rw [←factors_product]
    exact (factor_unit false v).mul (factor_unit true v)
  have eq : factor false v*factor true v=up.unit^5 := by
    apply Units.ext
    simpa only [factor,Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec] using factors_product v
  have zero : cl (factor false v)+cl (factor true v)=0 := by
    change Additive.ofMul (signedClassMap (factor false v)*signedClassMap (factor true v))=0
    rw [←map_mul,eq,map_pow]
    exact exponent (cl up.unit)
  change cl (factor false v/factor true v)=2 • cl (factor false v)
  change Additive.ofMul (signedClassMap (factor false v/factor true v))=_
  rw [_root_.map_div,ofMul_div]
  change cl (factor false v)-cl (factor true v)=2 • cl (factor false v)
  have twice {V : Type} [AddCommGroup V] (a b : V) (h : a+b=0) : a-b=2 • a := by
    rw [two_nsmul]
    linear_combination (norm := abel) -h
  exact twice (V:=Classes) _ _ zero

theorem ordinary_nonzero (s : ℕ) (hs : ¬5∣s) :
    s • (∑ i : Fin 16, SeventeenEvenSamples.weight i • ordinary (sample traceLift i))≠0 := by
  intro h
  apply signed_nonzero s hs
  have twice_sum {V : Type} [AddCommGroup V] (a : Fin 16 → V) :
      s • (∑ i : Fin 16, SeventeenEvenSamples.weight i • ((2:ℕ) • a i))=
        (2:ℕ) • (s • ∑ i : Fin 16, SeventeenEvenSamples.weight i • a i) := by
    rw [smul_comm 2 s]
    apply congrArg (fun x : V => s • x)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (SeventeenEvenSamples.weight i) (2:ℕ) (a i))
  calc
    _ = (2:ℕ) • (s • ∑ i : Fin 16, SeventeenEvenSamples.weight i • ordinary (sample traceLift i)) := by
      simpa only [signed_double] using twice_sum (V:=Classes) (fun i => ordinary (sample traceLift i))
    _ = 0 := by rw [h]; exact nsmul_zero (M:=Classes) 2

end
end Proofs.Beal.SeventeenEvenLocalCharacter
