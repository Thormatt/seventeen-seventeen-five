module

public import Proofs.Beal.SeventeenEvenGlobalFactors
public import Proofs.Beal.SeventeenDiskRelations
import all Proofs.Beal.SeventeenDiskHensel
import all Proofs.Beal.SeventeenOcticSamples
import all Proofs.Beal.SeventeenDiskRelations
import Mathlib.Tactic

/-! # An exact signed disk sum for a putative even-base solution -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenDiskRelations
open SeventeenOcticPrimitives SeventeenDiskPrimitives SeventeenDiskHensel SeventeenOcticSamples
open SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenEvenEndpoint SeventeenEvenDiskDifference
open SeventeenEvenLocalCharacter SeventeenDiskRelations SeventeenLocalDivisionPoint
noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five

/-- Ordinary fifth-power classes evaluated on a finite formal sum of disk points. -/
def readings : DiskSums →+ Classes := FreeAbelianGroup.lift ordinary

private theorem sample_integrals (P : Primitives) (c : Fin 16 → ℕ) :
    reducePair (integrals P.D P.I (sampleSum c))=∑ i, c i • SeventeenEvenSamples.column i := by
  have columns (i : Fin 16) : reducePair (P.D.value 0 (sample traceLift i),P.I.value 0 (sample traceLift i))=
      SeventeenEvenSamples.column i := SeventeenEvenSamples.primitive_columns P i
  simp only [sampleSum,map_sum,map_nsmul,integrals,FreeAbelianGroup.lift_apply_of,columns]

/-- Surjectivity onto pairs in the completion uses a finite sum of signed points,
via two varying disk parameters for the Hensel correction. -/
theorem cover (P : Primitives) : Function.Surjective (integrals P.D P.I) := by
  intro target
  obtain ⟨c,hc⟩ := SeventeenEvenSamples.spans (reducePair target)
  let base := sampleSum c
  have zero : reducePair (target-integrals P.D P.I base)=0 := by
    rw [map_sub,sample_integrals,hc,sub_self]
  obtain ⟨e,he⟩ := divide_difference _ zero
  let t := target-integrals P.D P.I base
  have hd : (5:R × R) ∣ t := ⟨e,by simpa only [t,nsmul_eq_mul,Nat.cast_ofNat] using he⟩
  obtain ⟨z,_,hz⟩ := lift_target (move P.D P.I) (by simp [move])
    (fun _ h => move_increment P.D P.I P.reduced h) t hd
  use base+(FreeAbelianGroup.of (z.2-z.1)+FreeAbelianGroup.of (1+z.1)
    -FreeAbelianGroup.of 0-FreeAbelianGroup.of 1)
  simp only [map_add,map_sub,integrals,FreeAbelianGroup.lift_apply_of]
  change integrals P.D P.I base+move P.D P.I z=target
  rw [hz]
  dsimp [t]
  abel

private theorem choose_sum (P : Primitives) (v : R × R) (s : ℕ) (ns : ¬5∣s)
    (dir : reducePair v=s • ∑ i : Fin 16, SeventeenEvenSamples.weight i • SeventeenEvenSamples.column i) :
    ∃ z : DiskSums, integrals P.D P.I z=v ∧ readings z≠0 := by
  let base := s • sampleSum (fun i => SeventeenEvenSamples.weight i)
  have zero : reducePair (v-integrals P.D P.I base)=0 := by
    rw [map_sub,sub_eq_zero,dir]
    simp only [base,map_nsmul,sample_integrals]
  obtain ⟨a,ha⟩ := divide_difference _ zero
  obtain ⟨q,hq⟩ := cover P a
  refine ⟨base+(5:ℕ) • q,?_,?_⟩
  · rw [map_add,map_nsmul _ 5,hq,←ha]
    abel
  · simp only [base,sampleSum,map_add,map_nsmul,map_sum,SeventeenLocalDivisionPoint.exponent,
      readings,FreeAbelianGroup.lift_apply_of]
    intro h
    exact ordinary_nonzero s ns ((_root_.add_zero _).symm.trans h)

/-- Starting with the integer equation, exact divided integral readings come
from a finite signed sum with nontrivial ordinary class. Its multiple matches
the two readings of the original point minus its signed rational basepoint. -/
theorem solution_relation (P : Primitives) {a b c : ℤ} (nz : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5) (even : (2:ℤ)∣a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers) (ep : Endpoint a b u n m w) (T U : R) (z : DiskSums),
      a+b=u^5 ∧ a*b=5^(m+1)*n ∧ 0<m ∧ Signed ep.X ep.Y T ∧ Signed delta (baseY ep.sign) U ∧
      readings z≠0 ∧ integrals P.D P.I (FreeAbelianGroup.of T-FreeAbelianGroup.of U)=
        (5^m:ℕ) • integrals P.D P.I z := by
  obtain ⟨u,n,m,w,ep,T,U,d,i,hsum,hab,hm,hT,hU,hD,hI,nonzero,dir⟩ :=
    SeventeenEvenSamples.solution_samples P nz prim eqn even
  let scalarValue := scalar ep.sign n u
  let s := scalarValue.val
  have cast_s : (s:κ five)=ZMod.castHom (dvd_refl 5) (κ five) scalarValue := by
    rw [←map_natCast (ZMod.castHom (dvd_refl 5) (κ five)) s]
    exact congrArg _ (ZMod.natCast_zmod_val _)
  have ns : ¬5∣s := fun h => nonzero (cast_s.symm.trans ((CharP.cast_eq_zero_iff _ 5 s).mpr h))
  have ds : reducePair (d,i)=s • ∑ j : Fin 16, SeventeenEvenSamples.weight j • SeventeenEvenSamples.column j := by
    change (residue d,residue i)=_
    rw [dir]
    simp only [SeventeenEvenSamples.primitive_columns]
    rw [←cast_s]
    let v := ∑ j : Fin 16, SeventeenEvenSamples.weight j • SeventeenEvenSamples.column j
    change (s:κ five) • v=s • v
    exact Nat.cast_smul_eq_nsmul _ _ _
  obtain ⟨z,hz,hc⟩ := choose_sum P (d,i) s ns ds
  refine ⟨u,n,m,w,ep,T,U,z,hsum,hab,hm,hT,hU,hc,?_⟩
  rw [hz,map_sub]
  apply Prod.ext
  · change _=(5^m:ℕ) • d
    simpa only [integrals,FreeAbelianGroup.lift_apply_of,Prod.fst_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hD
  · change _=(5^m:ℕ) • i
    simpa only [integrals,FreeAbelianGroup.lift_apply_of,Prod.snd_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hI

/-- The integer-only endpoint exhibits both the global linear factor of the
original signed difference and the nonzero local class of the divided readings. -/
theorem forced_sum {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (eqn : a^17+b^17=c^5) (even : (2:ℤ)∣a*b) :
    ∃ (P : Primitives) (u n : ℤ) (m : ℕ) (w : Integers) (ep : Endpoint a b u n m w)
      (T U : R) (z : DiskSums) (v : SeventeenLocalUnitReduction.Lˣ),
      a+b=u^5 ∧ a*b=5^(m+1)*n ∧ 0<m ∧ Signed ep.X ep.Y T ∧ Signed delta (baseY ep.sign) U ∧
      (v:SeventeenLocalUnitReduction.L)=SeventeenLocalUnitReduction.embedding
        ((b:SeventeenConductorSupport.E)+a*SeventeenConductorSupport.z) ∧
      readings (FreeAbelianGroup.of T-FreeAbelianGroup.of U)=SeventeenLocalCurveCharacter.unitClass v ∧
      readings z≠0 ∧ integrals P.D P.I (FreeAbelianGroup.of T-FreeAbelianGroup.of U)=
        (5^m:ℕ) • integrals P.D P.I z := by
  obtain ⟨P⟩ := primitives_exist
  obtain ⟨u,n,m,w,ep,T,U,z,sum,ab,hm,hT,hU,hc,eq⟩ := solution_relation P nz prim eqn even
  have nu : u≠0 := by
    intro hu
    rw [hu,zero_pow (by decide)] at sum
    have bneg : b= -a := by omega
    rw [bneg] at eqn
    have zero : c^5=0 := eqn.symm.trans (by ring)
    exact nz (by rw [eq_zero_of_pow_eq_zero zero,mul_zero])
  obtain ⟨_,v,hv,hd⟩ := SeventeenEvenGlobalFactors.ordinary_difference ep sum nu hT hU
  refine ⟨P,u,n,m,w,ep,T,U,z,v,sum,ab,hm,hT,hU,hv,?_,hc,eq⟩
  simpa only [map_sub,readings,FreeAbelianGroup.lift_apply_of] using hd

end
end Proofs.Beal.SeventeenEvenDiskRelations
