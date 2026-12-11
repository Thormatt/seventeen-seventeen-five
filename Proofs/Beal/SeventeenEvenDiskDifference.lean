module

public import Proofs.Beal.SeventeenEvenEndpoint
public import Proofs.Beal.SeventeenDiskHensel
import Mathlib.Tactic

/-! # The two octic primitive differences at the even-base endpoint -/

@[expose] public section
namespace Proofs.Beal.SeventeenEvenDiskDifference

open PowerSeries SeventeenEvenEndpoint SeventeenFiveCompletion SeventeenRamifiedParameter
open SeventeenOcticPrimitives SeventeenDiskPrimitives SeventeenDiskHensel
open scoped Topology
noncomputable section
local instance : Field (κ five) := Ideal.Quotient.field five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def center : R := (-evenConstant)^(5^7)

theorem center_fifth : (residue center)^5= -residue evenConstant := by
  rw [center,map_pow,←pow_mul,show 5^7*5=5^8 by decide,frobenius_eight,map_neg]

private theorem inverse_of_reduction (x : R) (nz : residue x≠0) :
    ∃ z : R, x*z=1 ∧ residue z=(residue x)⁻¹ := by
  let U := (residue_unit nz).unit
  have eq : x*(↑U⁻¹:R)=1 := by simpa only [IsUnit.unit_spec,U] using Units.mul_inv U
  refine ⟨_,eq,?_⟩
  exact (inv_eq_of_mul_eq_one_right (by simpa only [map_mul,map_one] using congrArg residue eq)).symm

/-- At a unit ordinate the sign fixes the residue of the infinity parameter. -/
structure Signed (X Y T : R) : Prop where
  square : (X-center)*T^2=1
  sign : residue (Y*T^5)=1
  coordinate : residue T=(residue (X-center))^2/residue Y

theorem signed_exists {X Y : R} (curve : Y^2=X^5+evenConstant) (ny : residue Y≠0) :
    ∃ T : R, Signed X Y T := by
  let d := X-center
  have fifth : (residue d)^5=(residue Y)^2 := by
    dsimp only [d]
    rw [map_sub,sub_pow_char,center_fifth]
    simpa only [map_pow,map_add,sub_neg_eq_add] using (congrArg residue curve).symm
  obtain ⟨iy,_,ri⟩ := inverse_of_reduction Y ny
  let b := d^2*iy
  have rb : residue b=residue d^2/residue Y := by simp only [b,map_mul,map_pow,ri,div_eq_mul_inv]
  have normal : residue (d*b^2)=1 := by
    rw [map_mul,map_pow,rb]
    field_simp [ny]
    linear_combination fifth
  obtain ⟨s,⟨ss,s1⟩,_⟩ := square_root_one five (d*b^2) normal
  obtain ⟨j,sj,rj⟩ := inverse_of_reduction s (s1 ▸ one_ne_zero)
  have rt : residue (b*j)=residue d^2/residue Y := by rw [map_mul,rb,rj,s1,inv_one,mul_one]
  refine ⟨b*j,⟨?_,?_,rt⟩⟩
  · change d*(b*j)^2=1
    rw [mul_pow,←mul_assoc,←ss,←mul_pow,sj,one_pow]
  · rw [map_mul,map_pow,rt]
    field_simp [ny]
    calc
      _ = ((residue d)^5)^2 := by ring
      _ = _ := by rw [fifth]; ring

/-- The ordinate reconstructed in the original infinity chart is the same
signed square root used to define the disk. -/
theorem Signed.ordinate {X Y T : R} (P : Signed X Y T) (curve : Y^2=X^5+evenConstant) :
    (Y*T^5)^2=(1+center*T^2)^5+evenConstant*T^10 ∧ residue (Y*T^5)=1 := by
  refine ⟨?_,P.sign⟩
  have e : X*T^2=1+center*T^2 := by linear_combination P.square
  rw [mul_pow,curve,add_mul,←pow_mul,show 5*2=2*5 by decide,pow_mul,←mul_pow,e]

private theorem displacement {X Y A B T U dx : R} {m : ℕ}
    (P : Signed X Y T) (Q : Signed A B U) (same : residue T=residue U)
    (x : X=A+5^m*dx) :
    ∃ v : R, T=U+5^m*v ∧
      (residue v*(residue U)^2,residue v)=
      (-residue dx/(2*residue B),-(residue (A-center))*residue dx/(2*residue B)) := by
  let C := A-center
  let J := C*(T+U)
  have sq : residue C*(residue U)^2=1 := by simpa only [map_mul,map_pow,map_one] using congrArg residue Q.square
  have sign : residue B*(residue U)^5=1 := by simpa only [map_mul,map_pow] using Q.sign
  have un : residue U≠0 := by intro e; rw [e,zero_pow (by decide),mul_zero] at sq; exact zero_ne_one sq
  have cn : residue C≠0 := by intro e; rw [e,zero_mul] at sq; exact zero_ne_one sq
  have bn : residue B≠0 := by intro e; rw [e,zero_mul] at sign; exact zero_ne_one sign
  have two : (2:κ five)≠0 := mt (CharP.cast_eq_zero_iff (κ five) 5 2).mp (by decide)
  have rj : residue J=residue C*(2*residue U) := by simp only [J,map_mul,map_add,same,two_mul]
  obtain ⟨j,jj,_⟩ := inverse_of_reduction J (rj ▸ mul_ne_zero cn (mul_ne_zero two un))
  let v := -dx*T^2*j
  have chord : J*(T-U)=5^m*(-dx*T^2) := by
    dsimp only [J,C]
    linear_combination P.square-Q.square-T^2*x
  have move : T=U+5^m*v := by
    dsimp only [v]
    linear_combination j*chord-(T-U)*jj
  have vel : J*v= -dx*T^2 := by dsimp only [v]; linear_combination (-dx*T^2)*jj
  have slope := congrArg residue vel
  simp only [map_mul,map_pow,map_neg,rj,same] at slope
  have du : 2*residue v= -residue dx*(residue U)^3 := by
    linear_combination residue U*slope-2*residue v*sq
  have fa : residue v*(residue U)^2*(2*residue B)= -residue dx := by
    linear_combination residue B*(residue U)^2*du-residue dx*sign
  refine ⟨v,move,Prod.ext ((eq_div_iff (mul_ne_zero two bn)).mpr fa) ?_⟩
  apply (eq_div_iff (mul_ne_zero two bn)).mpr
  change residue v*(2*residue B)= -residue C*residue dx
  linear_combination residue C*fa-2*residue B*residue v*sq

private theorem primitive_step {G : R⟦X⟧} {r : ℕ} (D : IntegratedDifferential G r)
    (red : map residue G=1) {T U v : R} {m : ℕ} (hm : 0<m) (move : T=U+5^m*v) :
    ∃ h : R, D.value 0 T-D.value 0 U=5^m*h ∧ residue h=residue v*(residue U)^r := by
  obtain ⟨b,hb⟩ := increment D red U v m hm
  refine ⟨v*U^r+5*b,?_,?_⟩
  · rw [move]
    rw [pow_succ] at hb
    linear_combination hb
  · simp only [map_add,map_mul,map_pow,map_ofNat,show (5:κ five)=0 from CharP.cast_eq_zero _ _,zero_mul,add_zero]

private theorem reduced_density {S G : R⟦X⟧} (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C center*X^2)^5+C evenConstant*X^10) : map residue G=1 := by
  let : CharP (κ five)⟦X⟧ 5 := charP_of_injective_ringHom (C : κ five →+* (κ five)⟦X⟧).injective 5
  have z : (C (residue center):(κ five)⟦X⟧)^5= -C (residue evenConstant) := by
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

/-- The even twist supplies its own signed reciprocal series and its two
convergent primitives in the octic completion. -/
structure Primitives where
  S : R⟦X⟧
  G : R⟦X⟧
  D : IntegratedDifferential G 2
  I : IntegratedDifferential G 0
  s0 : constantCoeff S=1
  inverse : S*G=1
  square : S^2=(1+C center*X^2)^5+C evenConstant*X^10
  reduced : map residue G=1
  moments (t : R) :
    residue (D.value 0 t)=(residue t)^3/3-residue center*(residue t)^5/2 ∧
    residue (I.value 0 t)=residue t-(residue center)^2*(residue t)^5

theorem primitives_exist : Nonempty Primitives := by
  have mapped : five.map (ι five)=maximalIdeal := by
    calc
      _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
      _ = _ := by rw [Set.image_singleton,map_ofNat]; rfl
  have : IsAdicComplete maximalIdeal R := by
    rw [←mapped]
    exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing
  have : CompleteSpace R := ((IsAdic.isAdicComplete_iff (I:=maximalIdeal) rfl).mp inferInstance).1
  have : T2Space (κ five) := (IsAdic.isHausdorff_iff (I:=(⊥:Ideal (κ five))) rfl).mp inferInstance
  have : CharZero R := ⟨fun a b eq => Nat.cast_injective (R:=SeventeenOcticJacobian.Octic)
    (by simpa only [map_natCast] using congrArg SeventeenOcticJacobian.whole eq)⟩
  have continuous : Continuous residue := by
    apply (WithIdeal.uniformContinuous_of_map_le (f:=residue) ?_).continuous
    change (Ideal.span {(5:R)}).map residue ≤ ⊥
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
    simp [show (5:κ five)=0 from CharP.cast_eq_zero _ _]
  have units (n : ℕ) (hn : ¬5∣n) : IsUnit (n:R) :=
    residue_unit (by rw [map_natCast]; exact mt (CharP.cast_eq_zero_iff _ 5 n).mp hn)
  have adic (U : Set R) (hU : U∈𝓝 (0:R)) : ∃ n : ℕ, ∀ a : R, 5^n ∣ a → a∈U := by
    obtain ⟨n,_,hn⟩ := maximalIdeal.hasBasis_nhds_zero_adic.mem_iff.mp hU
    exact ⟨n,fun a ha => hn (by simpa [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha)⟩
  obtain ⟨h,hh⟩ := (residue_zero_iff (center^5+evenConstant)).mp
    (by rw [map_add,map_pow,center_fifth,neg_add_cancel])
  obtain ⟨S,G,D,I,s0,inv,sq,mom⟩ := disk_primitive_values residue continuous units adic center h evenConstant hh.symm
  exact ⟨⟨S,G,D,I,s0,inv,sq,reduced_density s0 inv sq,fun t => by simpa using mom 0 t⟩⟩

/-- Both actual points are represented in the octic disk. The normalized
differences of its two primitives have the signed nonzero leading direction. -/
theorem endpoint_difference {a b u n : ℤ} {m : ℕ} {w : Integers} (E : Endpoint a b u n m w)
    (hm : 0<m) {G : R⟦X⟧} (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0)
    (red : map residue G=1) :
    ∃ T U d i : R, Signed E.X E.Y T ∧ Signed delta (baseY E.sign) U ∧
      D.value 0 T-D.value 0 U=5^m*d ∧ I.value 0 T-I.value 0 U=5^m*i ∧
      let r := ZMod.castHom (dvd_refl 5) (κ five) (scalar E.sign n u)
      r≠0 ∧ (residue d,residue i)=(r/residue delta,(residue delta-residue center)*r/residue delta) := by
  obtain ⟨pc,qc,dx,dy⟩ := E.monic
  obtain ⟨bn,rn,dir⟩ := E.direction center
  have byn := right_ne_zero_of_mul bn
  obtain ⟨T,P⟩ := signed_exists pc (dy ▸ byn)
  obtain ⟨U,Q⟩ := signed_exists qc byn
  have xx : residue E.X=residue delta := by
    rw [dx,map_add,map_mul,map_pow,map_ofNat,show (5:κ five)=0 from CharP.cast_eq_zero _ _,
      zero_pow hm.ne',zero_mul,add_zero]
  have agree : residue T=residue U := by rw [P.coordinate,Q.coordinate,map_sub,map_sub,xx,dy]
  obtain ⟨v,mv,slope⟩ := displacement P Q agree dx
  obtain ⟨d,hd,rd⟩ := primitive_step D red hm mv
  obtain ⟨i,hi,ri⟩ := primitive_step I red hm mv
  refine ⟨T,U,d,i,P,Q,hd,hi,rn,?_⟩
  rw [rd,ri,pow_zero,mul_one]
  exact slope.trans (by simpa only [map_sub] using dir)

/-- For the original integer equation, the same primitive functions work for
every solution. The two unit parameters encode its point and rational basepoint. -/
theorem solution_difference (P : Primitives) {a b c : ℤ} (nz : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5) (even : (2:ℤ)∣a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers) (E : Endpoint a b u n m w) (T U d i : R),
      a+b=u^5 ∧ a*b=5^(m+1)*n ∧ 0<m ∧ Signed E.X E.Y T ∧ Signed delta (baseY E.sign) U ∧
      P.D.value 0 T-P.D.value 0 U=5^m*d ∧ P.I.value 0 T-P.I.value 0 U=5^m*i ∧
      let r := ZMod.castHom (dvd_refl 5) (κ five) (scalar E.sign n u)
      r≠0 ∧ (residue d,residue i)=(r/residue delta,(residue delta-residue center)*r/residue delta) := by
  obtain ⟨u,n,m,w,sum,ab,hm,_,_,⟨E⟩⟩ := of_solution nz prim eqn even
  obtain ⟨T,U,d,i,sT,sU,dD,dI,dir⟩ := endpoint_difference E hm P.D P.I P.reduced
  exact ⟨u,n,m,w,E,T,U,d,i,sum,ab,hm,sT,sU,dD,dI,dir⟩

end
end Proofs.Beal.SeventeenEvenDiskDifference
