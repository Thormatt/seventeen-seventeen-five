module

public import Proofs.Beal.SeventeenOcticJacobian
public import Proofs.Beal.SeventeenFiveDisks
import Mathlib.Tactic

/-! # The exact depth and direction of the even-base point at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenEndpoint

open SeventeenTraceField SeventeenFiveCompletion SeventeenRamifiedParameter SeventeenOcticJacobian
noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def delta : R := 2-ι five integralTrace

theorem residue_unit {v : R} (h : residue v≠0) : IsUnit v := by
  let J := RingHom.ker residue
  have : IsAdicComplete J R := by
    change IsAdicComplete (RingHom.ker (red five)) R
    rw [AdicCompletion.ker_evalOneₐ_eq_map five five.fg_of_isNoetherianRing]
    exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing
  let : IsLocalHom (Ideal.Quotient.mk J) :=
    isLocalHom_of_le_jacobson (HenselianRing.jac (R:=R) (I:=J))
  apply isUnit_of_map_unit (Ideal.Quotient.mk J)
  rw [←RingHom.quotientKerEquivOfSurjective_symm_apply (AdicCompletion.evalOneₐ_surjective five)]
  exact (isUnit_iff_ne_zero.mpr h).map _

private theorem five_ne : (5:R)≠0 := by
  intro h
  have e := congrArg whole h
  simp only [map_ofNat,map_zero] at e
  norm_num at e

private theorem zero_five : (5:κ five)=0 := CharP.cast_eq_zero _ 5

/-- On the unit branch the first surviving term of the fifth power lowers
the depth by exactly one when taking its fifth root. -/
theorem root_direction {m : ℕ} {x q : R}
    (hx : x^5=1-5^(m+1)*delta*q) :
    ∃ v : R, x=1+5^m*v ∧ residue v= -residue delta*residue q := by
  have red := congrArg residue hx
  simp only [map_pow,map_sub,map_one,map_mul,map_ofNat,zero_five,
    zero_pow (Nat.succ_ne_zero m),zero_mul,sub_zero] at red
  have x1 : residue x=1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=5)
    rw [sub_pow_char,red,one_pow,sub_self]
  obtain ⟨b,hb⟩ := (residue_zero_iff (x-1)).mp (by rw [map_sub,x1,map_one,sub_self])
  let A := 1+5*(2*b+10*b^2+25*b^3+25*b^4)
  have ra : residue A=1 := by simp only [A,map_add,map_one,map_mul,map_ofNat,zero_five,zero_mul,add_zero]
  let unit := (residue_unit (ra ▸ one_ne_zero)).unit
  have ua : (unit:R)=A := IsUnit.unit_spec _
  have deriv : x^5-1=5*(x-1)*(unit:R) := by
    rw [ua,show x=1+5*b by linear_combination hb]
    dsimp [A]
    ring
  have v := hx
  rw [pow_succ'] at v
  have eq : (x-1)*(unit:R) = 5^m*(-delta*q) := by
    apply mul_left_cancel₀ five_ne
    linear_combination v-deriv
  refine ⟨(-delta*q)*(↑unit⁻¹:R),?_,?_⟩
  · have h := congrArg (fun w : R => w*(↑unit⁻¹:R)) eq
    simp only [mul_assoc,Units.mul_inv, mul_one] at h
    linear_combination h
  · have one : residue (↑unit⁻¹:R)=1 := by
      have h := congrArg residue (Units.mul_inv unit)
      simpa only [map_mul,ua,ra,one_mul,map_one] using h
    rw [map_mul,map_mul,map_neg,one,mul_one]

/-- Data in the octic integers, including the chosen sign at the rational
endpoint. Here x=w/u² and y=(a-b)/(a+b). -/
structure Endpoint (a b u n : ℤ) (m : ℕ) (w : Integers) where
  x : R
  y : R
  v : R
  sign : ℤ
  sign_cases : sign=1 ∨ sign= -1
  abscissa : x*(u:R)^2=ι five w
  ordinate : y*((a:R)+b)=(a:R)-b
  x_depth : x=1+5^m*v
  x_lead : residue v= -residue delta*((n:κ five)/(u:κ five)^10)
  leading_nonzero : residue v≠0
  y_residue : residue y=(sign:κ five)
  curve : delta*y^2=4*x^5-(4-delta)

theorem two_unit : IsUnit (2:R) :=
  residue_unit (by rw [map_ofNat]; exact (mt (CharP.cast_eq_zero_iff (κ five) 5 2).mp (by decide)))

def half : R := ↑two_unit.unit⁻¹

theorem two_half : 2*half=1 := by
  simpa only [half,two_unit.unit_spec] using Units.mul_inv two_unit.unit

def evenConstant : R := -delta^5*(4-delta)*half^2

def baseY (s : ℤ) : R := delta^3*s*half

def scalar (s n u : ℤ) : ZMod 5 := s*n/u^10

variable {a b u n : ℤ} {m : ℕ} {w : Integers}

def Endpoint.X (E : Endpoint a b u n m w) : R := delta*E.x
def Endpoint.Y (E : Endpoint a b u n m w) : R := delta^3*E.y*half

theorem Endpoint.monic (E : Endpoint a b u n m w) :
    E.Y^2=E.X^5+evenConstant ∧ (baseY E.sign)^2=delta^5+evenConstant ∧
      E.X=delta+5^m*(delta*E.v) ∧ residue E.Y=residue (baseY E.sign) := by
  have sign_sq : (E.sign:R)^2=1 := by rcases E.sign_cases with h|h <;> simp [h]
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [Endpoint.Y,Endpoint.X,evenConstant]
    linear_combination delta^5*half^2*E.curve + delta^5*E.x^5*(2*half+1)*two_half
  · dsimp only [baseY,evenConstant]
    linear_combination delta^6*half^2*sign_sq + delta^5*(2*half+1)*two_half
  · dsimp only [Endpoint.X]
    rw [E.x_depth]
    ring
  · simp only [Endpoint.Y,baseY,map_mul,map_intCast,E.y_residue]

/-- The first-order directions in the coordinates of the two differential
forms, at either signed endpoint, are prime-field multiples of the same pair. -/
theorem Endpoint.direction (E : Endpoint a b u n m w) (x₀ : R) :
    let d := residue delta
    let r := ZMod.castHom (dvd_refl 5) (κ five) (scalar E.sign n u)
    let dx := residue (delta*E.v)
    let den := 2*residue (baseY E.sign)
    den≠0 ∧ r≠0 ∧ (-dx/den,-(d-residue x₀)*dx/den)=(r/d,(d-residue x₀)*r/d) := by
  intro d r dx den
  have dn : d≠0 := ((delta_unit five).map residue).ne_zero
  have ss : (E.sign:κ five)^2=1 := by rcases E.sign_cases with h|h <;> simp [h]
  have sn : (E.sign:κ five)≠0 := by intro h; rw [h,zero_pow (by decide)] at ss; exact zero_ne_one ss
  have hh : 2*residue half=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg residue two_half
  have denom : den=d^3*(E.sign:κ five) := by
    dsimp only [den,baseY,d]
    simp only [map_mul,map_pow,map_intCast]
    linear_combination (residue delta)^3*(E.sign:κ five)*hh
  have dr : den≠0 := denom ▸ mul_ne_zero (pow_ne_zero _ dn) sn
  have rr : r=(E.sign:κ five)*(n:κ five)/(u:κ five)^10 := by
    simp only [r,scalar,map_div₀,map_mul,map_intCast,map_pow]
  have qn : (n:κ five)/(u:κ five)^10≠0 := by
    intro h
    exact E.leading_nonzero (by rw [E.x_lead,h,mul_zero])
  have rn : r≠0 := by rw [rr,mul_div_assoc]; exact mul_ne_zero sn qn
  have first : -dx/den=r/d := by
    rw [div_eq_div_iff dr dn,denom,rr,mul_div_assoc]
    dsimp only [dx]
    rw [map_mul,E.x_lead]
    change -(d*(-d*((n:κ five)/(u:κ five)^10)))*d=_
    linear_combination -(d^3*((n:κ five)/(u:κ five)^10))*ss
  exact ⟨dr,rn,Prod.ext first (by
    change -(d-residue x₀)*dx/den=(d-residue x₀)*r/d
    linear_combination (d-residue x₀)*first)⟩

private theorem build {a b u n : ℤ} {m : ℕ} {w : Integers}
    (sum : a+b=u^5) (product : a*b=5^(m+1)*n) (nu : ¬(5:ℤ)∣u) (nn : ¬(5:ℤ)∣n)
    (factor : (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=w^5) :
    Nonempty (Endpoint a b u n m w) := by
  have ur : (u:κ five)≠0 := mt (CharP.intCast_eq_zero_iff (κ five) 5 u).mp nu
  have nr : (n:κ five)≠0 := mt (CharP.intCast_eq_zero_iff (κ five) 5 n).mp nn
  let U := (residue_unit (by rw [map_intCast]; exact ur : residue (u:R)≠0)).unit
  have UU : (U:R)=(u:R) := IsUnit.unit_spec _
  let k : R := ↑U⁻¹
  have uk : (u:R)*k=1 := UU ▸ Units.mul_inv U
  let x := (ι five w)*k^2
  let y := ((a:R)-b)*k^5
  let q := (n:R)*k^10
  have sumR : (a:R)+b=(u:R)^5 := by simpa only [Int.cast_add,Int.cast_pow] using congrArg (fun j : ℤ => (j:R)) sum
  have prodR : (a:R)*b=(5:R)^(m+1)*n := by simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using congrArg (fun j : ℤ => (j:R)) product
  have product_one : (u:R)^10*k^10=1 := by rw [←mul_pow,uk,one_pow]
  have ff := congrArg (ι five) factor
  simp only [map_add,map_mul,map_pow,map_intCast] at ff
  have raw : (ι five w)^5=(u:R)^10-delta*((a:R)*b) := by
    rw [show (u:R)^10=((u:R)^5)^2 by ring,←sumR]
    dsimp only [delta]
    linear_combination -ff
  have fx : x^5=1-5^(m+1)*delta*q := by
    dsimp only [x,q]
    rw [mul_pow,raw,prodR,sub_mul,←pow_mul,product_one]
    ring
  have fy : y^2=1-4*(5^(m+1)*q) := by
    dsimp only [y,q]
    rw [mul_pow,←pow_mul,show ((a:R)-b)^2=(u:R)^10-4*((a:R)*b) by
      rw [show (u:R)^10=((u:R)^5)^2 by ring,←sumR]; ring,sub_mul,product_one,prodR]
    ring
  have kr : residue k=(u:κ five)⁻¹ := by
    have e := congrArg residue uk
    simp only [map_mul,map_intCast,map_one] at e
    exact (inv_eq_of_mul_eq_one_right e).symm
  have qr : residue q=(n:κ five)/(u:κ five)^10 := by simp only [q,map_mul,map_intCast,map_pow,kr,inv_pow,div_eq_mul_inv]
  obtain ⟨v,hv,rv⟩ := root_direction fx
  rw [qr] at rv
  have ry := congrArg residue fy
  simp only [map_pow,map_sub,map_one,map_mul,map_ofNat,zero_five,
    zero_pow (Nat.succ_ne_zero m),zero_mul,mul_zero,sub_zero] at ry
  have signs : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ residue y=(ε:κ five) := by
    rcases sq_eq_one_iff.mp ry with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  obtain ⟨ε,se,re⟩ := signs
  refine ⟨⟨x,y,v,ε,se,?_,?_,hv,rv,?_,re,?_⟩⟩
  · dsimp only [x]
    rw [mul_assoc,←mul_pow,mul_comm k,uk,one_pow,mul_one]
  · dsimp only [y]
    rw [sumR,mul_assoc,←mul_pow,mul_comm k,uk,one_pow,mul_one]
  · rw [rv]
    exact mul_ne_zero (neg_ne_zero.mpr ((delta_unit five).map residue).ne_zero) (div_ne_zero nr (pow_ne_zero _ ur))
  · linear_combination delta*fy-4*fx

/-- Starting at the integer equation, the depth m is positive and the
numerator of the normalized prime-field scalar is prime to five. -/
theorem of_solution {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (eqn : a^17+b^17=c^5) (even : (2:ℤ) ∣ a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers), a+b=u^5 ∧ a*b=5^(m+1)*n ∧ 0<m ∧
      ¬(5:ℤ)∣u ∧ ¬(5:ℤ)∣n ∧ Nonempty (Endpoint a b u n m w) := by
  have h17 : ¬(17:ℤ) ∣ a+b := fun h => SeventeenRamifiedLocal.ramified_odd prim eqn h even
  have cop := SeventeenFactorDescent.coprime_inputs prim eqn
  have hp : Prime (17:ℤ) := by norm_num
  obtain ⟨u,hu⟩ := SeventeenUnitSieve.sum_is_fifth (by decide : Odd 17) cop
    (hp.coprime_iff_not_dvd.mpr h17).symm eqn
  obtain ⟨_,w,hw⟩ := SeventeenEvenDescent.even_descent prim eqn h17 even
  obtain ⟨⟨l,hl⟩,ns⟩ := (SeventeenFiveDisks.disk_divisibility prim eqn).1 even
  have ln : l≠0 := by intro h; rw [h,mul_zero] at hl; exact nz (by rw [hl,zero_mul])
  have finite : FiniteMultiplicity (5:ℤ) l := Int.finiteMultiplicity_iff.mpr ⟨by decide,ln⟩
  obtain ⟨n,hn,nn⟩ := finite.exists_eq_pow_mul_and_not_dvd
  let m := multiplicity (5:ℤ) l+1
  have pr : a*b=5^(m+1)*n := by rw [hl,hn]; dsimp [m]; ring
  have nu : ¬(5:ℤ)∣u := fun h => ns (hu ▸ h.trans (dvd_pow_self _ (by decide : 5≠0)))
  exact ⟨u,n,m,w,hu,pr,Nat.succ_pos _,nu,nn,build hu pr nu nn hw⟩

end
end Proofs.Beal.SeventeenEvenEndpoint
