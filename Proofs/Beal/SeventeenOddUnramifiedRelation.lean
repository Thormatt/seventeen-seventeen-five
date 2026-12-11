module

public import Proofs.Beal.SeventeenOddUnramifiedSamples
public import Proofs.Beal.SeventeenDiskRelations
import all Proofs.Beal.SeventeenLocalFifthRoot
import all Proofs.Beal.SeventeenEvenLocalCharacter
import all Proofs.Beal.SeventeenDiskHensel
import all Proofs.Beal.SeventeenDiskRelations
import Mathlib.Tactic

/-! # A finite signed relation with nonzero ordinary class on the unramified odd disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddUnramifiedRelation
open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenOcticSamples
open SeventeenOddUnramifiedDisk SeventeenOddUnramifiedSamples
open SeventeenSampleCharacter SeventeenLocalFifthRoot SeventeenLocalDivisionPoint
open SeventeenOcticPrimitives SeventeenDiskHensel SeventeenDiskRelations
open PowerSeries
noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def branchA := oddBranch inclusion z17

theorem branch_square : branchA^2=inclusion twist :=
  (SeventeenOddUnramifiedSamples.branch_equations inclusion z17 SeventeenEvenLocalCharacter.quadratic).2

theorem branch_scale : B=(32*17^3)*branchA := by
  have e := (SeventeenOddUnramifiedSamples.branch_equations inclusion z17 SeventeenEvenLocalCharacter.quadratic).1
  apply one_minus_unit.mul_left_cancel
  change (1-z17)*B=(1-z17)*((32*17^3)*oddBranch inclusion z17)
  linear_combination branch_identity-16*17^3*e

def factorValue (positive : Bool) (v : R) : A :=
  let s : ℤ := if positive then 1 else -1
  inclusion (signedY v)+(s:A)*branchA*inclusion v^5

theorem factors_product (v : R) :
    factorValue false v * factorValue true v = inclusion (1+xOrigin*v^2)^5 := by
  have h := congrArg inclusion (signedY_spec v).1
  simp only [rad,map_add,map_mul,map_pow,map_one,←branch_square] at h
  simp only [factorValue,Bool.false_eq_true,ite_false,ite_true,Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,
    map_add,map_pow,map_mul,map_one]
  linear_combination h

theorem factor_unit (positive : Bool) (v : R) : IsUnit (factorValue positive v) := by
  let e : ℤ := if positive then 1 else -1
  have old := (red_unit _).mp (unit_factor v e)
  have z5 : (5:k17)=0 := killed 5
  have yr : ρ (inclusion (signedY v))=1 := by
    obtain ⟨s,hs⟩ := (residue_zero_iff (signedY v-1)).mp
      (by rw [map_sub,(signedY_spec v).2,map_one,sub_self])
    have h := congrArg (ρ.comp inclusion) hs
    simpa only [map_sub,map_one,map_mul,map_ofNat,z5,zero_mul,sub_eq_zero,RingHom.comp_apply] using h
  have br : ρ B=ρ branchA := by
    rw [branch_scale,map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
    have hs : (32*17^3:k17)=1 := by linear_combination 31443*z5
    rw [hs,one_mul]
  apply (red_unit _).mpr
  simp only [map_add,map_mul,map_intCast,map_pow,SeventeenLocalFifthRoot.ordinate_one,br] at old
  simpa only [e,factorValue,map_add,map_mul,map_intCast,map_pow,yr] using old

def factor (positive : Bool) (v : R) : Aˣ := (factor_unit positive v).unit

def total (positive : Bool) : Aˣ :=
  ∏ i : Fin 16, factor positive (sample traceLift i)^weight i

private theorem reduction (positive : Bool) :
    reduce25 (total positive : A)=sampleValue comparison root17 (if positive then 1 else -1) := by
  have rb : reduce25 branchA=oddBranch comparison root17 := by
    simp only [branchA,oddBranch,map_mul,map_sub,map_ofNat,reduce_inclusion,reduction_z]
  have rf (v : R) : reduce25 (factor positive v:A)=comparison (signedY v)+
      ((if positive then 1 else -1 : ℤ):Residues)*oddBranch comparison root17*comparison v^5 := by
    rw [factor,IsUnit.unit_spec,factorValue]
    simp only [map_add,map_mul,map_intCast,map_pow,reduce_inclusion,rb]
  unfold total sampleValue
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
  apply SeventeenOddUnramifiedSamples.actual_obstruction
  refine ⟨reduce25 b,?_⟩
  simpa only [map_mul,map_pow,reduction,Bool.false_eq_true,ite_false,ite_true] using congrArg reduce25 eq

theorem cyclotomic (s : ℕ) (hs : ¬5∣s) : ¬∃ y : E, (algebraMap H E quotient)^s=y^5 := by
  rintro ⟨y,hy⟩
  have h := congrArg (Algebra.norm H) hy
  rw [map_pow,map_pow,Algebra.norm_algebraMap,←pow_mul] at h
  have cop := Nat.coprime_comm.mp ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hs)
  exact unramified (remove_coprime_power _ quotient_ne (SeventeenEvenLocalCharacter.coprime_degree.mul_left cop) h)

def signedClass (i : Fin 16) : Classes := Additive.ofMul (signedClassMap
  (factor false (sample traceLift i)/factor true (sample traceLift i)))

theorem signed_nonzero (s : ℕ) (hs : ¬5∣s) :
    s • (∑ i : Fin 16, weight i • signedClass i) ≠ 0 := by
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

theorem signed_double (i : Fin 16) : signedClass i=2 • ordinary (sample traceLift i) := by
  let v := sample traceLift i
  let cl (u : Aˣ) : Classes := Additive.ofMul (signedClassMap u)
  have up : IsUnit (inclusion (1+xOrigin*v^2)) := by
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
    s • (∑ i : Fin 16, weight i • ordinary (sample traceLift i))≠0 := by
  intro h
  apply signed_nonzero s hs
  have twice_sum {V : Type} [AddCommGroup V] (a : Fin 16 → V) :
      s • (∑ i : Fin 16, weight i • ((2:ℕ) • a i))=
        (2:ℕ) • (s • ∑ i : Fin 16, weight i • a i) := by
    rw [smul_comm 2 s]
    apply congrArg (fun x : V => s • x)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (weight i) (2:ℕ) (a i))
  calc
    _ = (2:ℕ) • (s • ∑ i : Fin 16, weight i • ordinary (sample traceLift i)) := by
      simpa only [signed_double] using twice_sum (V:=Classes) (fun i => ordinary (sample traceLift i))
    _ = 0 := by rw [h]; exact nsmul_zero (M:=Classes) 2

private theorem reduced_density {S G : R⟦X⟧} (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C xOrigin*X^2)^5+C twist*X^10) : map residue G=1 := by
  let : CharP (κ five)⟦X⟧ 5 := charP_of_injective_ringHom (C : κ five →+* (κ five)⟦X⟧).injective 5
  have z : (C (residue xOrigin):(κ five)⟦X⟧)^5= -C (residue twist) := by
    rw [←map_pow,center_fifth,map_neg]
  have sq : (map residue S)^2=1 := by
    rw [←map_pow,square,map_add,map_pow,map_add,map_one,map_mul,map_C,map_pow,map_X,map_mul,map_C,map_pow,map_X,
      add_pow_char _ _ 5,one_pow,mul_pow,z,←pow_mul]
    norm_num
  have pos : map residue S=1 := by
    rcases sq_eq_one_iff.mp sq with h|h
    · exact h
    · have f := congrArg (coeff 0) h
      rw [coeff_map,coeff_zero_eq_constantCoeff_apply,s0,map_one,map_neg,coeff_one] at f
      have e : (1:κ five)= -1 := by simpa using f
      have two : (2:κ five)=0 := by linear_combination e
      exact ((by decide : ¬5∣2) ((CharP.cast_eq_zero_iff _ 5 2).mp two)).elim
  simpa only [map_mul,pos,one_mul,map_one] using congrArg (map residue) inv

def readings : DiskSums →+ Classes := FreeAbelianGroup.lift ordinary

theorem cover (P : Primitives) : Function.Surjective (integrals P.D P.I) := by
  intro target
  obtain ⟨c,e,he⟩ := approximate (fun i : Fin 16 => (P.D.value 0 (sample traceLift i),P.I.value 0 (sample traceLift i))) (columns P) target 1
  let t := 5*e
  obtain ⟨z,_,hz⟩ := lift_target (move P.D P.I) (by simp [move])
    (fun _ h => move_increment P.D P.I (reduced_density P.s0 P.inverse P.square) h) t (dvd_mul_right _ _)
  use sampleSum c + (FreeAbelianGroup.of (z.2-z.1)+FreeAbelianGroup.of (1+z.1)-
    FreeAbelianGroup.of 0-FreeAbelianGroup.of 1)
  simp only [sampleSum,map_sum,map_nsmul,map_add,map_sub,integrals,FreeAbelianGroup.lift_apply_of]
  change _ + move P.D P.I z = target
  rw [hz]
  simpa only [t,pow_one,nsmul_eq_mul,Nat.cast_ofNat] using he.symm

private theorem find_sum (P : Primitives) (target : R × R) (s : ℕ) (hs : ¬5∣s)
    (direction : reducePair target=(0,(s:κ five))) :
    ∃ z : DiskSums, integrals P.D P.I z=target ∧ readings z≠0 := by
  let base := s • sampleSum (fun i => weight i)
  have red : reducePair (target-integrals P.D P.I base)=0 := by
    rw [map_sub,sub_eq_zero,direction]
    simp only [base,map_nsmul,weighted_reduction P.D P.I (columns P)]
    exact Prod.ext (smul_zero s).symm (by change _=s • (1:κ five); rw [nsmul_eq_mul,mul_one])
  obtain ⟨a,ha⟩ := (residue_zero_iff _).mp (congrArg Prod.fst red)
  obtain ⟨b,hb⟩ := (residue_zero_iff _).mp (congrArg Prod.snd red)
  have eq : target-integrals P.D P.I base=(5:ℕ) • (a,b) :=
    Prod.ext (by simpa [nsmul_eq_mul] using ha) (by simpa [nsmul_eq_mul] using hb)
  obtain ⟨v,hv⟩ := cover P (a,b)
  refine ⟨base+(5:ℕ) • v,?_,?_⟩
  · rw [map_add,map_nsmul _ 5,hv,←eq]
    abel
  · simp only [base,sampleSum,map_add,map_nsmul,map_sum,SeventeenLocalDivisionPoint.exponent,readings,
      FreeAbelianGroup.lift_apply_of]
    intro h
    exact ordinary_nonzero s hs ((_root_.add_zero (s • ∑ i : Fin 16,
      weight i • ordinary (sample traceLift i))).symm.trans h)

/-- The same finite signed combination has the divided readings of the integer
point and a nontrivial ordinary fifth-power class in the full local field. -/
theorem solution_relation (P : Primitives) {a b c : ℤ}
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (away : ¬(17:ℤ)∣a+b) (odd : ¬(2:ℤ)∣a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers) (pt : DiskPoint a b u n m w) (z : DiskSums),
      a+b=u^5 ∧ 0<m ∧ readings z≠0 ∧
      integrals P.D P.I (FreeAbelianGroup.of ((u:R)*(pt.scale:R)))=(5^m:ℕ) • integrals P.D P.I z := by
  obtain ⟨u,n,m,w,hs,hm,_,_,ns,_,⟨pt⟩⟩ := SeventeenOddUnramifiedDisk.of_solution prim eqn away odd
  obtain ⟨dx,dy,dir⟩ := divided_readings P pt hm
  let scalar := leading a n
  have cast_s : (scalar.val:κ five)=ZMod.castHom (dvd_refl 5) (κ five) scalar := by
    rw [←map_natCast (ZMod.castHom (dvd_refl 5) (κ five)) scalar.val]
    exact congrArg _ (ZMod.natCast_zmod_val _)
  have ne : ¬5∣scalar.val := fun h => ns ((ZMod.castHom (dvd_refl 5) (κ five)).injective
    (by rw [←cast_s,map_zero]; exact (CharP.cast_eq_zero_iff _ 5 _).mpr h))
  obtain ⟨z,hz,nontriv⟩ := find_sum P (P.D.value m ((n:R)*(pt.scale:R)),P.I.value m ((n:R)*(pt.scale:R))) scalar.val ne (dir.trans (congrArg (Prod.mk 0) cast_s.symm))
  refine ⟨u,n,m,w,pt,z,hs,hm,nontriv,?_⟩
  rw [hz]
  simp only [integrals,FreeAbelianGroup.lift_apply_of,Prod.smul_mk,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact Prod.ext dx dy

end
end Proofs.Beal.SeventeenOddUnramifiedRelation
