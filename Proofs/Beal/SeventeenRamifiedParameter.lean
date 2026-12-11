module

public import Proofs.Beal.SeventeenFiveDisks
public import Proofs.Beal.SeventeenRamifiedSieve
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # The signed local disk parameter forced by a ramified odd solution -/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedParameter

open NumberField Polynomial SeventeenTraceField SeventeenUnitSieve

abbrev Integers := 𝓞 K
abbrev LocalIntegers (P : Ideal Integers) := AdicCompletion P Integers
abbrev κ (P : Ideal Integers) := Integers ⧸ P
noncomputable local instance (P : Ideal Integers) [P.IsMaximal] : Field (κ P) := Ideal.Quotient.field P
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable abbrev red (P : Ideal Integers) : LocalIntegers P →+* κ P :=
  (AdicCompletion.evalOneₐ P).toRingHom
noncomputable abbrev ι (P : Ideal Integers) := algebraMap Integers (LocalIntegers P)

private theorem congruence_complete (P : Ideal Integers) :
    IsAdicComplete (RingHom.ker (red P)) (LocalIntegers P) := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map P P.fg_of_isNoetherianRing]
  exact AdicCompletion.isAdicComplete_self P P.fg_of_isNoetherianRing

private theorem unit_of_residue {R k : Type*} [CommRing R] [Field k]
    (ρ : R →+* k) (surj : Function.Surjective ρ) [HenselianRing R (RingHom.ker ρ)]
    {x : R} (hx : ρ x ≠ 0) : IsUnit x := by
  let I := RingHom.ker ρ
  let : IsLocalHom (Ideal.Quotient.mk I) :=
    isLocalHom_of_le_jacobson (HenselianRing.jac (R:=R) (I:=I))
  apply isUnit_of_map_unit (Ideal.Quotient.mk I)
  rw [←RingHom.quotientKerEquivOfSurjective_symm_apply surj]
  exact (isUnit_iff_ne_zero.mpr hx).map _

private theorem hensel_square {R k : Type*} [CommRing R] [Field k]
    (ρ : R →+* k) (surj : Function.Surjective ρ) [HenselianRing R (RingHom.ker ρ)]
    {D r : R} (hD : ρ D=(ρ r)^2) (hr : 2*ρ r≠0) :
    ∃ d : Rˣ, (d:R)^2=D ∧ ρ (d:R)=ρ r := by
  let f : R[X] := X^2-C D
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have root : f.eval r ∈ RingHom.ker ρ := by
    change ρ (f.eval r)=0
    simp [f,hD]
  have deriv : IsUnit (Ideal.Quotient.mk (RingHom.ker ρ) (f.derivative.eval r)) := by
    rw [←RingHom.quotientKerEquivOfSurjective_symm_apply surj]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    simpa [f,derivative_X_pow,map_ofNat,one_add_one_eq_two] using hr
  obtain ⟨d,hd,he⟩ := HenselianRing.is_henselian f hf r root deriv
  have hs : d^2=D := by simpa [f,IsRoot.def,sub_eq_zero] using hd
  have heq : ρ d = ρ r := by
    apply sub_eq_zero.mp
    simpa only [←map_sub] using (show ρ (d-r)=0 from he)
  have unit := unit_of_residue ρ surj (heq ▸ right_ne_zero_of_mul hr)
  exact ⟨unit.unit,by simpa only [IsUnit.unit_spec] using hs,by simpa only [IsUnit.unit_spec] using heq⟩

private theorem scalar_fifth (k : Type*) [Field k] [CharP k 5] (a : ℤ) :
    (a:k)^5=a := map_intCast (frobenius k 5) a

private theorem trace_ne_two (k : Type*) [Field k] [CharP k 5] (ρ : Integers →+* k) :
    2-ρ integralTrace ≠ 0 := by
  have ht : traceRelation (ρ integralTrace)=0 := by
    simpa [traceRelation,map_ofNat] using congrArg ρ trace_is_root
  intro h
  rw [←sub_eq_zero.mp h] at ht
  norm_num [traceRelation] at ht
  exact (by decide : ¬ 5 ∣ 17) ((CharP.cast_eq_zero_iff k 5 17).mp ht)

private theorem reduced_root {k : Type*} [Field k] [CharP k 5] (ρ : Integers →+* k)
    {a b : ℤ} {w : Integers} (hab : (b:k) = -a)
    (hw : (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=(2-integralTrace)*w^5) :
    ρ w = (a:k)^2 := by
  have H := congrArg ρ hw
  simp only [map_add,map_mul,map_pow,map_sub,map_intCast,map_ofNat,hab] at H
  have he : ρ w ^ 5 = (a:k)^2 := by
    apply mul_left_cancel₀ (trace_ne_two k ρ)
    linear_combination -H
  apply (frobenius k 5).injective
  change ρ w ^ 5 = ((a:k)^2)^5
  rw [pow_right_comm,scalar_fifth,he]

/-- A unit v for which the disk parameter is u*v at the integer point.
The equation for its square fixes the abscissa. The last equality chooses
the branch whose normalized ordinate reduces to one. -/
structure SignedParameter (P : Ideal Integers) [P.IsMaximal]
    (x₀ : LocalIntegers P) (a b u : ℤ) (w : Integers) where
  unit : (LocalIntegers P)ˣ
  square : (4*ι P w-x₀*(u:LocalIntegers P)^2)*(unit:LocalIntegers P)^2=1
  residue : red P (unit:LocalIntegers P) = (2*(a:κ P))⁻¹
  sign : red P (16*((a:LocalIntegers P)-b)*(unit:LocalIntegers P)^5)=1

private theorem signed_parameter (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5]
    (x₀ : LocalIntegers P) {a b u : ℤ} {w : Integers}
    (ha : ¬ (5:ℤ) ∣ a) (hb : (b:κ P) = -a) (hu : (5:ℤ) ∣ u)
    (hw : (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=(2-integralTrace)*w^5) :
    Nonempty (SignedParameter P x₀ a b u w) := by
  let : IsAdicComplete (RingHom.ker (red P)) (LocalIntegers P) := congruence_complete P
  let ρ := red P
  let D := 4*ι P w-x₀*(u:LocalIntegers P)^2
  let r : LocalIntegers P := 2*(a:LocalIntegers P)
  have wa : ρ (ι P w) = (a:κ P)^2 := by
    exact reduced_root (k:=κ P) (Ideal.Quotient.mk P) hb hw
  have u0 := (CharP.intCast_eq_zero_iff (κ P) 5 u).mpr hu
  have a0 := mt (CharP.intCast_eq_zero_iff (κ P) 5 a).mp ha
  have h2 : (2:κ P)≠0 := fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff _ 5 2).mp h)
  have hr : ρ r = 2*(a:κ P) := by simp [r,map_ofNat]
  have hD : ρ D=(ρ r)^2 := by simp [D,hr,wa,u0,map_ofNat]; ring
  have hn : ρ r ≠ 0 := hr ▸ mul_ne_zero h2 a0
  obtain ⟨d,hs,hd⟩ := hensel_square ρ (AdicCompletion.evalOneₐ_surjective P) hD (mul_ne_zero h2 hn)
  have hi : ρ (↑d⁻¹:LocalIntegers P)=(2*(a:κ P))⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (mul_ne_zero h2 a0)).mp
    rw [←hr,←hd,←map_mul,d.inv_mul,map_one]
  refine ⟨⟨d⁻¹,?_,hi,?_⟩⟩
  · change D * (↑d⁻¹:LocalIntegers P)^2=1
    rw [←hs,←mul_pow,d.mul_inv,one_pow]
  · have hp : (2*(a:κ P))^5=2*(a:κ P) := by
      simpa only [Int.cast_mul,Int.cast_ofNat] using scalar_fifth (κ P) (2*a)
    have h16 : (16:κ P)=1 := by
      have h5 : (5:κ P)=0 := CharP.cast_eq_zero _ _
      linear_combination 3*h5
    change ρ _=1
    simp only [map_mul,map_sub,map_ofNat,map_intCast,map_pow,hi,inv_pow,hp,hb,h16,one_mul]
    rw [sub_neg_eq_add,←two_mul,mul_inv_cancel₀ (mul_ne_zero h2 a0)]

/-- A prime of the real conductor-17 field at which these completions exist. -/
theorem prime_above_five : ∃ P : Ideal Integers, P.IsMaximal ∧ (5:Integers) ∈ P := by
  let p : Ideal ℤ := Ideal.span {(5:ℤ)}
  let : p.IsMaximal := ((Ideal.span_singleton_prime (by decide : (5:ℤ)≠0)).mpr
    (show Prime (5:ℤ) by norm_num)).isMaximal (by simp)
  obtain ⟨P,hP,hp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=Integers) p
    (fun x => by simp +contextual)
  refine ⟨P,hP,?_⟩
  have hmem : (5:ℤ) ∈ P.under ℤ := hp ▸ Ideal.subset_span (by simp)
  exact_mod_cast hmem

/-- Normalized disk parameter after removing the exact power of 5 in u. -/
def tangentScalar (a n : ℤ) : ZMod 5 :=
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  (n:ZMod 5)/(2*(a:ZMod 5))

theorem scalar_ne_zero {a n : ℤ} (ha : ¬(5:ℤ) ∣ a) (hn : ¬(5:ℤ) ∣ n) :
    tangentScalar a n ≠ 0 := by
  unfold tangentScalar
  apply div_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp hn)
  exact mul_ne_zero (by decide) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha)

theorem normalized_residue (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5]
    {x₀ : LocalIntegers P} {a b u n : ℤ} {w : Integers} (m : ℕ) (hn : u=5^m*n)
    (v : SignedParameter P x₀ a b u w) :
    (u:LocalIntegers P)*(v.unit:LocalIntegers P) =
      5^m*((n:LocalIntegers P)*(v.unit:LocalIntegers P)) ∧
    red P ((n:LocalIntegers P)*(v.unit:LocalIntegers P)) =
      ZMod.castHom (dvd_refl 5) (κ P) (tangentScalar a n) := by
  constructor
  · have hu : (u:LocalIntegers P)=5^m*(n:LocalIntegers P) := by
      simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using congrArg (fun q : ℤ => (q:LocalIntegers P)) hn
    rw [hu,mul_assoc]
  · rw [map_mul,map_intCast,v.residue,tangentScalar,map_div₀,map_mul,map_intCast,map_intCast,map_ofNat,
      div_eq_mul_inv]

/-- The two possible square roots of the disk equation are distinguished by
their residual sign in the completed ring. -/
theorem select_branch (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5]
    {S S' : LocalIntegers P} (sq : S'^2=S^2) (hS : red P S=1) (hS' : red P S'=1) : S'=S := by
  let : IsAdicComplete (RingHom.ker (red P)) (LocalIntegers P) := congruence_complete P
  have hu : IsUnit (S'+S) := unit_of_residue (red P) (AdicCompletion.evalOneₐ_surjective P) (by
    rw [map_add,hS',hS,one_add_one_eq_two]
    exact fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff _ 5 2).mp h))
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination sq

/-- Every unit congruent to one has exactly one square root congruent to
one in the completed ring at a prime over 5. -/
theorem square_root_one (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5]
    (D : LocalIntegers P) (hD : red P D=1) :
    ∃! S : LocalIntegers P, S^2=D ∧ red P S=1 := by
  let : IsAdicComplete (RingHom.ker (red P)) (LocalIntegers P) := congruence_complete P
  have hn : (2:κ P) ≠ 0 := fun h => (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff _ 5 2).mp h)
  obtain ⟨d,hd,hr⟩ := hensel_square (red P) (AdicCompletion.evalOneₐ_surjective P)
    (r:=1) (by simpa only [map_one,one_pow] using hD) (by simpa only [map_one,mul_one] using hn)
  rw [map_one] at hr
  exact ⟨d,⟨hd,hr⟩,fun y hy => select_branch P (hy.1.trans hd.symm) hr hy.2⟩

theorem delta_unit (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5] :
    IsUnit (2-ι P integralTrace) := by
  let : IsAdicComplete (RingHom.ker (red P)) (LocalIntegers P) := congruence_complete P
  apply unit_of_residue (red P) (AdicCompletion.evalOneₐ_surjective P)
  rw [map_sub,map_ofNat]
  exact trace_ne_two (κ P) (Ideal.Quotient.mk P)

/-- The constant term of the ramified genus-two curve in the completion. -/
noncomputable def curveConstant (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5] :
    LocalIntegers P :=
  -(2^8*17^8*(2+ι P integralTrace))*(↑(delta_unit P).unit⁻¹:LocalIntegers P)

theorem constant_eq (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5] :
    (2-ι P integralTrace)*curveConstant P = -(2^8*17^8*(2+ι P integralTrace)) := by
  unfold curveConstant
  have hi : (2-ι P integralTrace)*(↑(delta_unit P).unit⁻¹:LocalIntegers P)=1 := by
    simpa only [IsUnit.unit_spec] using (delta_unit P).unit.mul_inv
  rw [mul_left_comm,hi,mul_one]

private theorem integral_curve {R : Type*} [CommRing R] (a b u w t d : R)
    (ht : IsUnit (2-t)) (hd : (2-t)*d = -(2^8*17^8*(2+t)))
    (hs : a+b=17^4*u^5) (hw : a^2+b^2+t*(a*b)=(2-t)*w^5) :
    (16*(a-b))^2=(4*w)^5+d*u^10 := by
  have hs' : (a+b)^2=17^8*u^10 := by rw [hs]; ring
  apply ht.mul_left_cancel
  linear_combination 1024*hw-256*(2+t)*hs'-u^10*hd

/-- Set T=u*v and S=16(a−b)v⁵ using the chosen unit. These exact disk
equations give the original point after clearing its denominators. S is
the unique square root with residue one. -/
theorem point_on_disk (P : Ideal Integers) [P.IsMaximal] [CharP (κ P) 5]
    {x₀ : LocalIntegers P} {a b u : ℤ} {w : Integers}
    (v : SignedParameter P x₀ a b u w) (hs : a+b=17^4*u^5)
    (hw : (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=(2-integralTrace)*w^5) :
    let e := (v.unit : LocalIntegers P)
    let T := (u:LocalIntegers P)*e
    let S := 16*((a:LocalIntegers P)-b)*e^5
    (4*ι P w)*e^2=1+x₀*T^2 ∧ 16*((a:LocalIntegers P)-b)*T^5=S*(u:LocalIntegers P)^5 ∧
    S^2=(1+x₀*T^2)^5+curveConstant P*T^10 ∧ red P S=1 ∧
    ∀ S', S'^2=(1+x₀*T^2)^5+curveConstant P*T^10 → red P S'=1 → S'=S := by
  dsimp only
  let e := (v.unit : LocalIntegers P)
  let T := (u:LocalIntegers P)*e
  let S := 16*((a:LocalIntegers P)-b)*e^5
  have hab : (a:LocalIntegers P)+b=17^4*(u:LocalIntegers P)^5 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using congrArg (fun q : ℤ => (q:LocalIntegers P)) hs
  have hraw := congrArg (ι P) hw
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_intCast] at hraw
  have curve := integral_curve _ _ _ _ _ _ (delta_unit P) (constant_eq P) hab hraw
  have hx : (4*ι P w)*e^2=1+x₀*T^2 := by
    dsimp only [T]
    linear_combination v.square
  have hS : S^2=(1+x₀*T^2)^5+curveConstant P*T^10 := by
    rw [←hx]
    dsimp only [S,T]
    rw [mul_pow,curve]
    ring
  refine ⟨hx,by ring,hS,v.sign,?_⟩
  intro S' h' r'
  exact select_branch P (h'.trans hS.symm) v.sign r'

/-- The original integer equation supplies u, w and a positive depth.
At every place over 5 and every integral origin x₀ it selects a signed
parameter. After division by 5^m its residue is the nonzero prime-field
scalar n/(2a), with u=5^m n. -/
theorem of_solution {a b c : ℤ} (nonzero : a*b*c ≠ 0)
    (prim : Int.gcd (Int.gcd a b) c=1) (eqn : a^17+b^17=c^5)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) :
    ∃ (u n : ℤ) (m : ℕ) (w : Integers), a+b=17^4*u^5 ∧ 0<m ∧ u=5^m*n ∧
      ¬(5:ℤ) ∣ n ∧ tangentScalar a n ≠ 0 ∧
      (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=(2-integralTrace)*w^5 ∧
      ∀ (P : Ideal Integers) [P.IsMaximal], (5:Integers) ∈ P →
        ∀ x₀ : LocalIntegers P, Nonempty (SignedParameter P x₀ a b u w) := by
  obtain ⟨u,v,hu,_,hc,_⟩ := SeventeenRamifiedDescent.integer_descent prim eqn h17
  obtain ⟨_,w,hw⟩ := SeventeenRamifiedSieve.untwisted prim eqn h17 odd
  have hu0 : u ≠ 0 := by rintro rfl; simp [hc] at nonzero
  obtain ⟨hab,hdiv⟩ := (SeventeenFiveDisks.disk_divisibility prim eqn).2 odd
  have ha : ¬(5:ℤ) ∣ a := fun h => hab (dvd_mul_of_dvd_left h b)
  have hs : (5:ℤ) ∣ a+b := (by decide : (5:ℤ) ∣ 3125).trans hdiv
  have h5 := hs
  rw [hu] at h5
  have hp : Prime (5:ℤ) := by norm_num
  have h5u := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h5).resolve_left (by decide))
  have finite : FiniteMultiplicity (5:ℤ) u := Int.finiteMultiplicity_iff.mpr ⟨by decide,hu0⟩
  obtain ⟨n,hn,hunit⟩ := finite.exists_eq_pow_mul_and_not_dvd
  refine ⟨u,n,_,w,hu,Nat.pos_of_ne_zero ((multiplicity_ne_zero finite).mpr h5u),hn,hunit,
    scalar_ne_zero ha hunit,hw,?_⟩
  intro P _ hP x₀
  let : CharP (κ P) 5 := (CharP.charP_iff_prime_eq_zero (R:=κ P) (by decide : Nat.Prime 5)).mpr (by
    change (5:κ P)=0
    have hz := (Ideal.Quotient.eq_zero_iff_mem (I:=P)).mpr hP
    simpa only [map_ofNat] using hz)
  have H := (CharP.intCast_eq_zero_iff (κ P) 5 (a+b)).mpr hs
  rw [Int.cast_add] at H
  apply signed_parameter P x₀ ha _ h5u hw
  linear_combination H

end Proofs.Beal.SeventeenRamifiedParameter
