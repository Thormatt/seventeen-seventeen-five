module

public import Proofs.Beal.SeventeenConductorUnits
public import Proofs.Beal.SeventeenKummerSeparation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! # Descent values fixed under inversion of the fifth root of unity -/

@[expose] public section
namespace Proofs.Beal.SeventeenUnitDescent

open Polynomial SeventeenConductorSupport SeventeenConductorUnits SeventeenKummerEvaluation

def hExponent : (ZMod 85)ˣ := ⟨69,69,by decide,by decide⟩

/-- The involution fixing the seventeenth root and inverting the fifth root. -/
noncomputable def h : E ≃ₐ[ℚ] E := SeventeenStickelberger.sigma hExponent

theorem h_zeta : h ζ = ζ^69 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 85 E h primitive85.pow_eq_one]
  simp [h,SeventeenStickelberger.sigma,hExponent,ZMod.val_ofNat]

theorem h_z : h z = z := by
  change h (ζ^5) = ζ^5
  rw [map_pow,h_zeta,←pow_mul,show 69*5=85*4+5 by decide,pow_add,pow_mul,
    primitive85.pow_eq_one,one_pow,one_mul]

theorem h_xi : h ξ = ξ⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero 17 (primitive85.ne_zero (by decide)))).mp
  change h (ζ^17)*ζ^17=1
  rw [map_pow,h_zeta,←pow_mul,←pow_add,show 69*17+17=85*14 by decide,pow_mul,
    primitive85.pow_eq_one,one_pow]

theorem h_branch (t : Twist) : h (branch t) = branch t := by
  cases t <;> simp only [branch,ratio,map_mul,map_pow,map_ofNat,map_div₀,map_sub,map_add,map_one,map_inv₀,h_z]

noncomputable def normH : E →* E := MonoidHom.id E * h.toMonoidHom
noncomputable def unitNorm : U →* E :=
  normH.comp ((algebraMap O E).toMonoidHom.comp (Units.coeHom O))

private theorem denominator_ne_zero (i : Fin 16) :
    1-(z^(i.val%8+1))⁻¹*ξ^(i.val/8+1) ≠ 0 := by
  let m := i.val%8+1
  let n := i.val/8+1
  have hz : z^m ≠ 0 := pow_ne_zero m (primitive_z.ne_zero (by decide))
  have hv : (ξ^n)^5=1 := by
    rw [pow_right_comm]
    change ((ζ^17)^5)^n = 1
    rw [←pow_mul ζ 17 5,primitive85.pow_eq_one,one_pow]
  intro H
  have he : (z^m)⁻¹*ξ^n=1 := (sub_eq_zero.mp H).symm
  have eq : ξ^n=z^m := by
    have he' := congrArg (fun x : E => z^m*x) he
    simpa only [←mul_assoc,mul_inv_cancel₀ hz,one_mul,mul_one] using he'
  rw [eq,←pow_mul] at hv
  have hd := primitive_z.dvd_of_pow_eq_one _ hv
  have hm : ¬ 17 ∣ m*5 := by dsimp [m]; omega
  exact hm hd

private theorem generator_norm (i : Fin 16) :
    unitNorm (minusUnit i) = (z^(i.val%8+1))^2 := by
  let r := z^(i.val%8+1)
  let v := ξ^(i.val/8+1)
  have hr : h r = r := by dsimp [r]; rw [map_pow,h_z]
  have hv : h v = v⁻¹ := by dsimp [v]; rw [map_pow,h_xi,inv_pow]
  have ha : 1-r⁻¹*v ≠ 0 := denominator_ne_zero i
  have hb : 1-r⁻¹*v⁻¹ ≠ 0 := by
    have hb' := h.injective.ne ha
    simpa only [map_sub,map_one,map_zero,map_mul,map_inv₀,hr,hv] using hb'
  change (((minusUnit i : U) : O) : E) * h (((minusUnit i : U) : O) : E) = _
  rw [minus_value]
  change ((1-r*v)/(1-r⁻¹*v))* h ((1-r*v)/(1-r⁻¹*v))=r^2
  rw [map_div₀,map_sub,map_sub,map_one,map_mul,map_mul,map_inv₀,hr,hv]
  exact SeventeenKummerSeparation.conjugate_unit_product r v
    (pow_ne_zero _ (primitive_z.ne_zero (by decide)))
    (pow_ne_zero _ (pow_ne_zero _ (primitive85.ne_zero (by decide)))) ha hb

theorem negative_norm_fifth {η : U} (hη : η ∈ negativeUnits) :
    ∃ b : E, unitNorm η = b^5 := by
  induction hη using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    let r := z^(i.val%8+1)
    have hr : r^17=1 := by dsimp [r]; rw [pow_right_comm,primitive_z.pow_eq_one,one_pow]
    refine ⟨r^14,?_⟩
    rw [generator_norm]
    change r^2 = (r^14)^5
    conv_rhs => rw [←pow_mul,show 14*5=17*4+2 by decide,pow_add,pow_mul,hr,one_pow,one_mul]
  | one => exact ⟨1,by rw [map_one,one_pow]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨a*b,by rw [map_mul,ha,hb,mul_pow]⟩
  | inv u _ hu =>
    obtain ⟨a,ha⟩ := hu
    refine ⟨a⁻¹,?_⟩
    have hmap := map_mul unitNorm u u⁻¹
    rw [mul_inv_cancel,map_one,ha] at hmap
    have hz : a^5 ≠ 0 := left_ne_zero_of_mul_eq_one hmap.symm
    apply (mul_left_cancel₀ hz)
    rw [←hmap,inv_pow,mul_inv_cancel₀ hz]

private theorem fifth_of_square {x y : E} (hx : x ≠ 0) (he : x^2=y^5) :
    x=(y^3/x)^5 := by
  rw [div_pow,←pow_mul,show 3*5=5*3 by decide,pow_mul,←he,←pow_mul]
  exact (eq_div_iff (pow_ne_zero 5 hx)).mpr (by ring)

/-- A descent value fixed by h with a negative-unit representative is a fifth
power in the actual conductor-85 field. -/
theorem fixed_fifth {x : E} (hx : h x=x)
    (hu : ∃ (η : U) (w : E), η ∈ negativeUnits ∧ x=(η:O) • w^5) :
    ∃ y : E, x=y^5 := by
  by_cases zero : x=0
  · exact ⟨0,by simp [zero]⟩
  obtain ⟨η,w,hη,hw⟩ := hu
  obtain ⟨b,hb⟩ := negative_norm_fifth hη
  have he : x = ((η:O):E)*w^5 := hw
  have H := congrArg normH he
  rw [map_mul,map_pow] at H
  change x * h x = unitNorm η * (normH w)^5 at H
  rw [hx,hb,←mul_pow,←pow_two] at H
  exact ⟨_,fifth_of_square zero H⟩

/-- For divisor data fixed by both j and h, the evaluated ratio on every
twist is trivial modulo fifth powers, under the two classical ideal relations. -/
theorem descent_fifth (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (t : Twist) {u v : E[X]}
    (hu : u.Monic) (hd : u.natDegree ≤ 2) (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (fu : u.map h.toRingHom=u) (fv : v.map h.toRingHom=v)
    (hc : u ∣ X^5+C ((branch t)^2)-v^2) :
    ∃ y : E, value u v (branch t)/value u v (-branch t)=y^5 := by
  apply fixed_fifth _ (descent_negative_unit hS hR t hu hd ju jv hc)
  rw [map_div₀]
  have H (b : E) : h (value u v b)=value u v (h b) := by
    change h.toRingHom (value u v b)=_
    rw [value_map,fu,fv]
    rfl
  rw [H,H,map_neg,h_branch]

/-- The single evaluated factor used in the cyclic-cover descent has a
nonzero fifth root in E for data over the common fixed field of j and h. -/
theorem descent_factor_fifth (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (t : Twist) {u v : E[X]}
    (hu : u.Monic) (hd : u.natDegree ≤ 2) (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (fu : u.map h.toRingHom=u) (fv : v.map h.toRingHom=v)
    (hc : u ∣ X^5+C ((branch t)^2)-v^2) :
    ∃ y : Eˣ, value u v (branch t)=(y:E)^5 := by
  let a := value u v (branch t)
  let b := value u v (-branch t)
  let c := (-1:E)^u.natDegree * u.coeff 0
  have hp : a*b=c^5 := product_eq_fifth hu (branch t) hc
  have hprod : a*b ≠ 0 := hp ▸ pow_ne_zero 5 (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) (avoids_branch t jv hc))
  obtain ⟨d,hd⟩ := descent_fifth hS hR t hu hd ju jv fu fv hc
  change a/b=d^5 at hd
  have he : a^2=(d*c)^5 := by
    rw [mul_pow,←hd,←hp]
    field_simp [right_ne_zero_of_mul hprod]
  have result := fifth_of_square (left_ne_zero_of_mul hprod) he
  have hn : (d*c)^3/a ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 5 ≠ 0)] at result
    exact left_ne_zero_of_mul hprod result
  exact ⟨Units.mk0 _ hn,result⟩

/-- A fifth power modulo the fourth power of a polynomial has zero
logarithmic derivative modulo its third power, after clearing the denominator. -/
theorem fifth_derivative {P a b y : (ZMod 5)[X]} (hy : P^4 ∣ a-b*y^5) :
    P^3 ∣ derivative a*b-derivative b*a := by
  have hd : P^3 ∣ derivative (a-b*y^5) := pow_sub_one_dvd_derivative_of_pow_dvd hy
  have hc : P^3 ∣ a-b*y^5 := (pow_dvd_pow P (by decide : 3≤4)).trans hy
  have hz : derivative (y^5)=0 := by
    rw [derivative_pow]
    change C (5 : ZMod 5) * y^(5-1) * derivative y = 0
    rw [show (5 : ZMod 5)=0 by decide,C_0,zero_mul,zero_mul]
  have he : derivative (a-b*y^5)*b - derivative b*(a-b*y^5) =
      derivative a*b-derivative b*a := by
    rw [map_sub,derivative_mul,hz]
    ring
  exact he ▸ dvd_sub (dvd_mul_of_dvd_left hd b) (dvd_mul_of_dvd_right hc _)

private theorem integral_polynomial (s : O) : ∃ f : ℤ[X], s=aeval gen f := by
  obtain ⟨f,hf⟩ := primitive85.integralPowerBasis.exists_eq_aeval' s
  exact ⟨f,by simpa only [IsPrimitiveRoot.integralPowerBasis_gen,gen] using hf⟩

/-- Reduction of an actual integral fifth-power congruence in the number field
forces the derivative test on its chosen integral numerator and denominator. -/
theorem integral_fifth_derivative {a b : ℤ[X]} {s : O}
    (hy : (5:O) ∣ aeval gen a - aeval gen b * s^5) :
    let reduce := Polynomial.map (Int.castRingHom (ZMod 5))
    (cyclotomic 17 (ZMod 5))^3 ∣ derivative (reduce a)*reduce b - derivative (reduce b)*reduce a := by
  obtain ⟨t,ht⟩ := hy
  obtain ⟨y,ry⟩ := integral_polynomial s
  obtain ⟨v,rv⟩ := integral_polynomial t
  have hr : aeval gen (a-b*y^5-5*v) = 0 := by
    rw [map_sub,map_sub,map_mul,map_mul,map_pow,map_ofNat,←ry,←rv,ht,sub_self]
  have hp := minpoly.isIntegrallyClosed_dvd gen.isIntegral hr
  have hmin : minpoly ℤ gen=cyclotomic 85 ℤ := by
    rw [←minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective O E)]
    exact (cyclotomic_eq_minpoly primitive85 (by decide)).symm
  rw [hmin] at hp
  let red := Int.castRingHom (ZMod 5)
  have hm := Polynomial.map_dvd red hp
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcycl : cyclotomic 85 (ZMod 5)=(cyclotomic 17 (ZMod 5))^4 :=
    cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 5) (by decide : ¬5 ∣ 17)
  rw [map_cyclotomic, hcycl] at hm
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat] at hm
  have hz : (5 : (ZMod 5)[X]) = 0 := by
    exact CharP.cast_eq_zero _ 5
  rw [hz,zero_mul,sub_zero] at hm
  exact fifth_derivative hm

end Proofs.Beal.SeventeenUnitDescent
