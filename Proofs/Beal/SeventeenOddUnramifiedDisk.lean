module

public import Proofs.Beal.SeventeenEvenEndpoint
public import Proofs.Beal.SeventeenOddTangent
import all Proofs.Beal.SeventeenRamifiedParameter
import all Proofs.Beal.SeventeenOcticPrimitives
import Mathlib.Tactic

/-! # The signed infinity disk for the odd unramified exponent-17 equation -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddUnramifiedDisk
open PowerSeries SeventeenTraceField SeventeenRamifiedParameter SeventeenFiveCompletion
open SeventeenEvenEndpoint SeventeenOcticPrimitives SeventeenDiskPrimitives
open scoped Topology PowerSeries
noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Square of the branch point (17/2)(1+ζ)/(1−ζ), expressed in the real octic ring. -/
def twist : R := -(17^2*(2+ι five integralTrace))*half^2*(↑(delta_unit five).unit⁻¹:R)

theorem twist_eq : 4*delta*twist= -(17^2*(2+ι five integralTrace)) := by
  have inv : delta*(↑(delta_unit five).unit⁻¹:R)=1 := by
    simpa only [delta,IsUnit.unit_spec] using (delta_unit five).unit.mul_inv
  have h4 : 4*half^2=1 := by linear_combination (2*half+1)*two_half
  dsimp only [twist]
  linear_combination -(17^2*(2+ι five integralTrace))*(4*half^2*inv+h4)

def xOrigin : R := (-twist)^(5^7)

theorem center_fifth : (residue xOrigin)^5= -residue twist := by
  rw [xOrigin,map_pow,←pow_mul,show 5^7*5=5^8 by decide,frobenius_eight,map_neg]

def rad (T : R) : R := (1+xOrigin*T^2)^5+twist*T^10

theorem rad_residue (T : R) : residue (rad T)=1 := by
  simp only [rad,map_add,map_pow,map_mul,map_one,add_pow_char,one_pow,mul_pow,←pow_mul,center_fifth]
  ring

def signedY (T : R) : R := (square_root_one five (rad T) (rad_residue T)).choose

theorem signedY_spec (T : R) : (signedY T)^2=rad T ∧ residue (signedY T)=1 :=
  (square_root_one five (rad T) (rad_residue T)).choose_spec.1

def leading (a n : ℤ) : ZMod 5 := (n:ZMod 5)/(17*a)

structure DiskPoint (a b u n : ℤ) (m : ℕ) (w : Integers) where
  scale : Rˣ
  depth : (u:R)*(scale:R)=5^m*((n:R)*(scale:R))
  abscissa : ι five w*(scale:R)^2=1+xOrigin*((u:R)*(scale:R))^2
  ordinate : signedY ((u:R)*(scale:R))=17*((a:R)-b)*half*(scale:R)^5
  direction : residue ((n:R)*(scale:R))=ZMod.castHom (dvd_refl 5) (κ five) (leading a n)

private theorem build {a b u n : ℤ} {m : ℕ} {w : Integers}
    (hs : a+b=u^5) (hn : u=5^m*n) (hu : (5:ℤ)∣u) (ha : ¬(5:ℤ)∣a)
    (hw : (2-integralTrace)*w^5=17^2*((a:Integers)^2+(b:Integers)^2+integralTrace*(a*b))) :
    Nonempty (DiskPoint a b u n m w) := by
  let : IsAdicComplete (RingHom.ker residue) R := SeventeenRamifiedParameter.congruence_complete five
  have az : (a:κ five)≠0 := mt (CharP.intCast_eq_zero_iff (κ five) 5 a).mp ha
  have uz := (CharP.intCast_eq_zero_iff (κ five) 5 u).mpr hu
  have bneg : (b:κ five)= -a := by
    have h := congrArg (fun x : ℤ => (x:κ five)) hs
    simp only [Int.cast_add,Int.cast_pow,uz,zero_pow (by decide : 5≠0)] at h
    linear_combination h
  have h17 : (17:κ five)≠0 := mt (CharP.cast_eq_zero_iff _ 5 17).mp (by decide)
  have h2 : (2:κ five)≠0 := mt (CharP.cast_eq_zero_iff _ 5 2).mp (by decide)
  let r := 17*(a:R)
  have rr : residue r=17*(a:κ five) := by simp only [r,map_mul,map_ofNat,map_intCast]
  have rn : residue r≠0 := rr ▸ mul_ne_zero h17 az
  have fifth : (17*(a:κ five))^5=17*a := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using SeventeenRamifiedParameter.scalar_fifth (κ five) (17*a)
  have wr : residue (ι five w)=(17*(a:κ five))^2 := by
    let ρ := residue.comp (ι five)
    have h := congrArg ρ hw
    simp only [map_sub,map_mul,map_pow,map_ofNat,map_add,map_intCast,bneg] at h
    apply (frobenius (κ five) 5).injective
    change (ρ w)^5=((17*(a:κ five))^2)^5
    rw [pow_right_comm,fifth]
    apply mul_left_cancel₀ (SeventeenRamifiedParameter.trace_ne_two (κ five) ρ)
    linear_combination h
  let D := ι five w-xOrigin*(u:R)^2
  have Dr : residue D=(residue r)^2 := by simp only [D,map_sub,map_mul,map_pow,map_intCast,uz,wr,rr]; ring
  obtain ⟨e,es,er⟩ := SeventeenRamifiedParameter.hensel_square residue (AdicCompletion.evalOneₐ_surjective five) Dr (mul_ne_zero h2 rn)
  let v : Rˣ := e⁻¹
  have vr : residue (v:R)=(17*(a:κ five))⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (mul_ne_zero h17 az)).mp
    rw [←rr,←er,←map_mul,show (v:R)*↑e=1 from e.inv_mul,map_one]
  let T := (u:R)*(v:R)
  have ex : ι five w*(v:R)^2=1+xOrigin*T^2 := by
    have dx : D*(v:R)^2=1 := by rw [←es,←mul_pow,show (e:R)*↑v=1 from e.mul_inv,one_pow]
    dsimp only [T]
    dsimp only [D] at dx
    linear_combination dx
  have ss : (a:R)+b=(u:R)^5 := by simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun x : ℤ => (x:R)) hs
  have hwR := congrArg (ι five) hw
  simp only [map_mul,map_sub,map_ofNat,map_pow,map_add,map_intCast] at hwR
  have h10 : ((a:R)+b)^2=(u:R)^10 := by rw [ss]; ring
  have cy : (17*((a:R)-b))^2=4*((ι five w)^5+twist*(u:R)^10) := by
    apply (delta_unit five).mul_left_cancel
    have ht := twist_eq
    dsimp only [delta] at ht
    linear_combination -4*hwR-17^2*(2+ι five integralTrace)*h10-(u:R)^10*ht
  let S := 17*((a:R)-b)*half*(v:R)^5
  have Y2 : S^2=rad T := by
    have h4 : 4*half^2=1 := by linear_combination (2*half+1)*two_half
    rw [rad,←ex]
    dsimp only [S,T]
    rw [mul_pow,mul_pow,cy]
    linear_combination ((ι five w)^5+twist*(u:R)^10)*(v:R)^10*h4
  have y1 : residue S=1 := by
    have halfR := congrArg residue two_half
    simp only [map_mul,map_ofNat,map_one] at halfR
    simp only [S,map_mul,map_sub,map_intCast,map_ofNat,map_pow,vr,inv_pow,fifth,bneg,sub_neg_eq_add,←two_mul]
    calc
      _ = (2*residue half)*((17*(a:κ five))*(17*(a:κ five))⁻¹) := by ring
      _ = 1 := by rw [halfR,mul_inv_cancel₀ (mul_ne_zero h17 az),one_mul]
  have un : (u:R)=5^m*(n:R) := by exact_mod_cast hn
  refine ⟨⟨v,by rw [un,mul_assoc],ex,select_branch five ((signedY_spec T).1.trans Y2.symm) y1 (signedY_spec T).2,?_⟩⟩
  · rw [map_mul,map_intCast,vr,leading,map_div₀,map_mul,map_intCast,map_intCast,map_ofNat,div_eq_mul_inv]

theorem of_solution {a b c : ℤ} (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (away : ¬(17:ℤ)∣a+b) (odd : ¬(2:ℤ)∣a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers), a+b=u^5 ∧ 0<m ∧ u=5^m*n ∧
      ¬(5:ℤ)∣n ∧ leading a n ≠ 0 ∧
      (2-integralTrace)*w^5=17^2*((a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)) ∧
      Nonempty (DiskPoint a b u n m w) := by
  obtain ⟨u,_,hs,_,_,_⟩ := SeventeenOddDescent.odd_sum_fifth prim eqn away odd
  obtain ⟨w,hw⟩ := SeventeenOddTangent.numerator prim eqn away odd
  obtain ⟨hab,hs5⟩ := (SeventeenFiveDisks.disk_divisibility prim eqn).2 odd
  have ha : ¬(5:ℤ)∣a := fun h => hab (dvd_mul_of_dvd_left h b)
  have u0 : u≠0 := by intro e; rw [e,zero_pow (by decide)] at hs; exact away (hs ▸ dvd_zero _)
  have hu := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (hs ▸ (by decide : (5:ℤ)∣3125).trans hs5)
  have fin := (Int.finiteMultiplicity_iff (a:=5) (b:=u)).mpr ⟨by decide,u0⟩
  obtain ⟨n,hn,hn5⟩ := fin.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,n,_,w,hs,Nat.pos_of_ne_zero ((multiplicity_ne_zero fin).mpr hu),hn,hn5,?_,hw,build hs hn hu ha hw⟩
  exact div_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp hn5)
    (mul_ne_zero (by decide) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha))

structure Primitives where
  S : R⟦X⟧
  G : R⟦X⟧
  D : IntegratedDifferential G 2
  I : IntegratedDifferential G 0
  s0 : constantCoeff S=1
  inverse : S*G=1
  square : S^2=(1+C xOrigin*X^2)^5+C twist*X^10
  moments (m : ℕ) (v : R) :
    residue (D.value m v)=(if m=0 then (residue v)^3/3-residue xOrigin*(residue v)^5/2 else 0) ∧
    residue (I.value m v)=(if m=0 then residue v-(residue xOrigin)^2*(residue v)^5 else residue v)

theorem primitives_exist : Nonempty Primitives := by
  obtain ⟨h,hh⟩ := (residue_zero_iff (xOrigin^5+twist)).mp (by rw [map_add,map_pow,center_fifth,neg_add_cancel])
  obtain ⟨S,G,D,I,c,inv,sq,mom⟩ := disk_primitive_values residue SeventeenOcticPrimitives.residue_continuous
    SeventeenOcticPrimitives.nat_units SeventeenOcticPrimitives.adic_basis xOrigin h twist hh.symm
  exact ⟨⟨S,G,D,I,c,inv,sq,mom⟩⟩

/-- The scalar times (0,1) is the reduced pair of the exact divided readings
on the same signed point that represents the original integer solution. -/
theorem divided_readings (P : Primitives) {a b u n : ℤ} {m : ℕ} {w : Integers}
    (pt : DiskPoint a b u n m w) (pos : 0<m) :
    let T := (u:R)*(pt.scale:R)
    let V := (n:R)*(pt.scale:R)
    P.D.value 0 T=5^m*P.D.value m V ∧ P.I.value 0 T=5^m*P.I.value m V ∧
    (residue (P.D.value m V),residue (P.I.value m V))=
      (0,ZMod.castHom (dvd_refl 5) (κ five) (leading a n)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [pt.depth]; exact (P.D.rescale_value SeventeenOcticPrimitives.adic_basis m _).symm
  · rw [pt.depth]; exact (P.I.rescale_value SeventeenOcticPrimitives.adic_basis m _).symm
  · obtain ⟨d,i⟩ := P.moments m ((n:R)*(pt.scale:R))
    simp only [ite_eq_right (Nat.ne_of_gt pos),pt.direction] at d i
    exact Prod.ext d i

end
end Proofs.Beal.SeventeenOddUnramifiedDisk
