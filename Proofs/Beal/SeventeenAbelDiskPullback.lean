module

public import Proofs.Beal.SeventeenGlobalIsogenyLift
public import Proofs.Beal.SeventeenReductionCharts
public import Mathlib.Tactic

/-! # Pulling the two normalized good-disk integrals back to the full sample disk -/

@[expose] public section
namespace Proofs.Beal.SeventeenAbelDiskPullback

open PowerSeries SeventeenDiskPrimitives SeventeenReductionCharts
open scoped PowerSeries
noncomputable section

section Series
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem sub_constant {t : K⟦X⟧} (ht : constantCoeff t=0) (f : K⟦X⟧) :
    constantCoeff (f.subst t) = constantCoeff f :=
  constantCoeff_subst_of_constantCoeff_zero ht f

/-- The reciprocal square root with constant coefficient one. -/
theorem reciprocal_of_one (f : K⟦X⟧) (hc : constantCoeff f = 1) :
    ∃ g : K⟦X⟧, constantCoeff g = 1 ∧ g^2*f = 1 := by
  obtain ⟨B,b0,bs,_⟩ := reciprocal_branch (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K) ≠ 0))
  let z := f-1
  have z0 : constantCoeff z = 0 := by simp [z,hc]
  have hz := HasSubst.of_constantCoeff_zero' z0
  let h := substAlgHom (R := K) hz
  refine ⟨h B, ?_, ?_⟩
  · simp only [h,coe_substAlgHom,sub_constant z0,b0]
  · have hX : h X = z := substAlgHom_X hz
    have eq := congrArg h bs
    simpa only [map_mul,map_add,map_pow,map_one,hX,z,add_sub_cancel] using eq

/-- The primitive over the coefficient field with its constant term fixed to zero. -/
def integral (f : K⟦X⟧) : K⟦X⟧ := mk fun n =>
  match n with
  | 0 => 0
  | j+1 => coeff j f / ((j+1:ℕ):K)

omit [CharZero K] in
@[simp] theorem integral_zero (f : K⟦X⟧) : constantCoeff (integral f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,integral,coeff_mk]

@[simp] theorem integral_derivative (f : K⟦X⟧) : derivative (integral f) = f := by
  ext n
  rw [coeff_derivative,integral,coeff_mk]
  simp only [Nat.cast_succ]
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero n) : (n:K)+1 ≠ 0)

def goodSquare (a π : K) : K⟦X⟧ := quintic (C a) (C π) 1 (X^2)

omit [CharZero K] in
theorem good_constant (a π : K) : constantCoeff (goodSquare a π) = 1 := by
  simp [goodSquare,quintic]

def inverseRoot (f : K⟦X⟧) (hc : constantCoeff f = 1) := (reciprocal_of_one f hc).choose

theorem inverseRoot_spec (f : K⟦X⟧) (hc : constantCoeff f = 1) :
    constantCoeff (inverseRoot f hc) = 1 ∧ inverseRoot f hc ^ 2 * f = 1 :=
  (reciprocal_of_one f hc).choose_spec

def centerFactor (δ : K) : K⟦X⟧ := inverseRoot (1+C δ*X^2) (by simp)
def chartParameter (μ δ : K) : K⟦X⟧ := C μ * X * centerFactor δ
def goodReciprocal (a π : K) := inverseRoot (goodSquare a π) (good_constant a π)

theorem center_spec (δ : K) :
    constantCoeff (centerFactor δ) = 1 ∧ centerFactor δ^2*(1+C δ*X^2) = 1 :=
  inverseRoot_spec _ _
theorem parameter_zero (μ δ : K) : constantCoeff (chartParameter μ δ) = 0 := by simp [chartParameter]

theorem parameter_derivative (μ δ : K) :
    derivative (chartParameter μ δ) = C μ * centerFactor δ^3 := by
  let H := centerFactor δ
  let B := 1+C δ*X^2
  have rel : H^2*B = 1 := (center_spec δ).2
  have drel := congrArg derivative rel
  simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, derivative_one] at drel
  have dB : derivative B = 2 * C δ * X := by
    dsimp [B]; rw [map_add,derivative_one,zero_add,derivative_C_mul_X_sq,map_mul,map_ofNat]; ring
  rw [dB] at drel
  have cancel : (2:K⟦X⟧) ≠ 0 := by
    intro h
    exact (two_ne_zero : (2:K) ≠ 0) (by simpa only [map_ofNat,map_zero] using congrArg constantCoeff h)
  apply mul_left_cancel₀ cancel
  change 2*derivative (C μ * X * H) = _
  simp only [Derivation.leibniz,derivative_C,derivative_X]
  dsimp [B] at drel rel
  linear_combination C μ*X*H * drel - 2*C μ*(derivative H)*X*rel - 2*C μ*H*rel

private theorem substitute_square (a π θ μ o d : K) (ha : a*π^4 = 5)
    (hm : μ^2 = θ*π) (ht : θ^5 = -d) :
    (goodSquare a π).subst (chartParameter μ (o-θ)) =
    centerFactor (o-θ)^10 * ((1+C o*X^2)^5 + C d*X^10) := by
  let H := centerFactor (o-θ)
  let t := chartParameter μ (o-θ)
  let sub := substAlgHom (R := K) (HasSubst.of_constantCoeff_zero' (parameter_zero μ (o-θ)))
  have subX : sub X = t := substAlgHom_X _
  have subC (v : K) : sub (C v) = C v := sub.commutes v
  have changeChart : (goodSquare a π).subst t = quintic (C a) (C π) 1 (t^2) := by
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (parameter_zero μ (o-θ)))]
    change sub (quintic (C a) (C π) 1 (X^2)) = _
    simp only [quintic,map_add,map_mul,map_pow,map_one,map_ofNat,subC,subX]
  have A : C a * C π^4 = (5:K⟦X⟧) := by rw [← map_pow,←map_mul,ha,map_ofNat]
  have M : C μ^2 = C θ*C π := by rw [←map_pow,←map_mul,hm]
  have spec : H^2*(1+(C o-C θ)*X^2) = 1 := by simpa only [←map_sub] using (center_spec (o-θ)).2
  have changePow : (1 + C θ*(X^2*H^2)) = H^2*(1+C o*X^2) := by linear_combination -spec
  have td : C θ^5 = -C d := by rw [←map_pow,ht,map_neg]
  rw [changeChart,show t^2 = C μ^2*(X^2*H^2) by dsimp [t,chartParameter,H]; ring,
    quintic_change _ _ _ _ A M,changePow,mul_pow]
  rw [show (C θ*(X^2*H^2))^5 = C θ^5*X^10*H^10 by ring,td]
  change _ = H^10*_
  ring

theorem reciprocal_pullback (a π θ μ o d : K) (ha : a*π^4 = 5)
    (hm : μ^2 = θ*π) (ht : θ^5 = -d) (S G : K⟦X⟧) (s0 : constantCoeff S=1)
    (inv : S*G=1) (square : S^2=(1+C o*X^2)^5+C d*X^10) :
    (goodReciprocal a π).subst (chartParameter μ (o-θ)) * centerFactor (o-θ)^5 = G := by
  let t := chartParameter μ (o-θ)
  let H := centerFactor (o-θ)
  let sub := substAlgHom (R := K) (HasSubst.of_constantCoeff_zero' (parameter_zero μ (o-θ)))
  let y := sub (goodReciprocal a π)*H^5
  have sg : S ≠ 0 := by intro hz; simp [hz] at inv
  have h0 : constantCoeff y = 1 := by
    simp only [y,sub,coe_substAlgHom,map_mul,map_pow,sub_constant (parameter_zero ..),
      H,(center_spec _).1,goodReciprocal,(inverseRoot_spec _ _).1,one_pow,one_mul]
  have g0 : constantCoeff G = 1 := by simpa only [map_mul,s0,one_mul,map_one] using congrArg constantCoeff inv
  have bg := congrArg sub (inverseRoot_spec (goodSquare a π) (good_constant a π)).2
  change sub (goodReciprocal a π ^ 2 * goodSquare a π) = _ at bg
  rw [map_mul,map_pow,map_one] at bg
  have sh : sub (goodSquare a π) = H^10*S^2 := by rw [square]; simp only [sub,coe_substAlgHom]; exact substitute_square a π θ μ o d ha hm ht
  rw [sh] at bg
  have yp : y^2*S^2 = 1 := by dsimp only [y]; linear_combination bg
  have gp : G^2*S^2 = 1 := by rw [←mul_pow,mul_comm G S,inv,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ (pow_ne_zero 2 sg) (yp.trans gp.symm)) with eq|eq
  · simpa only [y,sub,coe_substAlgHom] using eq
  · have bad := congrArg constantCoeff eq
    rw [h0,map_neg,g0] at bad
    norm_num at bad

/-- The two good-model integrals are normalized at infinity. Their composite
power series give exactly the two original primitives with the indicated
change of basis and scalings. -/
theorem integral_pullback (a π θ μ o d : K) (ha : a*π^4 = 5)
    (hm : μ^2 = θ*π) (ht : θ^5 = -d) (S G : K⟦X⟧) (s0 : constantCoeff S=1)
    (inv : S*G=1) (square : S^2=(1+C o*X^2)^5+C d*X^10) :
    let t := chartParameter μ (o-θ)
    let B := goodReciprocal a π
    (integral (X^2*B)).subst t = C μ^3*integral (X^2*G) ∧
    (integral B).subst t = C μ*(integral G+C (o-θ)*integral (X^2*G)) := by
  let H := centerFactor (o-θ)
  let t := chartParameter μ (o-θ)
  let B := goodReciprocal a π
  have t0 : constantCoeff t=0 := parameter_zero ..
  have hs := HasSubst.of_constantCoeff_zero' t0
  have pull : B.subst t * H^5 = G := reciprocal_pullback a π θ μ o d ha hm ht S G s0 inv square
  have rel : H^2*(1+C (o-θ)*X^2) = 1 := (center_spec _).2
  constructor
  · apply PowerSeries.derivative.ext
    · rw [derivative_subst hs,integral_derivative,subst_mul hs,subst_pow hs,subst_X hs,
        parameter_derivative,Derivation.leibniz,Derivation.leibniz_pow,derivative_C,integral_derivative]
      change (C μ * X * H)^2*B.subst t*(C μ*H^3) = _
      rw [←pull]
      simp; ring
    · rw [sub_constant (parameter_zero μ (o-θ))]; simp
  · apply PowerSeries.derivative.ext
    · rw [derivative_subst hs,integral_derivative,parameter_derivative,Derivation.leibniz,derivative_C,
        map_add,Derivation.leibniz,derivative_C,integral_derivative,integral_derivative]
      change B.subst t * (C μ*H^3) = _
      rw [←pull]
      linear_combination -(B.subst t)*C μ*H^3 * rel
    · rw [sub_constant (parameter_zero μ (o-θ))]; simp

end Series

section Values
variable {A K : Type*} [CommRing A] [Field K] [CharZero K] (i : A →+* K)

omit [CharZero K] in
private theorem map_derivative (p : A⟦X⟧) :
    derivative (map i p) = map i (derivative p) := by
  ext n
  rw [coeff_derivative,coeff_map,coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

def primitiveSeries {G : A⟦X⟧} {r : ℕ} (D : IntegratedDifferential G r) : A⟦X⟧ :=
  X^(r+1)*mk D.term

private theorem primitive_map {G : A⟦X⟧} {r : ℕ} (D : IntegratedDifferential G r) :
    integral (X^r * map i G) = map i (primitiveSeries D) := by
  apply PowerSeries.derivative.ext
  · rw [integral_derivative,map_derivative,primitiveSeries,D.formal_derivative,map_mul,map_pow,map_X]
  · rw [integral_zero,← coeff_zero_eq_constantCoeff_apply,coeff_map]
    simp [primitiveSeries,coeff_X_pow_mul']

/-- Summing the full series agrees with the shifted coefficient convention
used to define the integrated differentials on the integral disk. -/
theorem sum_primitive {G : A⟦X⟧} {r : ℕ} (D : IntegratedDifferential G r)
    [TopologicalSpace A] [IsTopologicalAddGroup A] (v : A)
    (hs : HasSum (fun j => D.term j*v^(j+r+1)) (D.value 0 v)) :
    HasSum (fun n => coeff n (primitiveSeries D)*v^n) (D.value 0 v) := by
  let f (n : ℕ) := coeff n (primitiveSeries D)*v^n
  have tail : HasSum (fun j => f (j+(r+1))) (D.value 0 v) := by
    simpa only [f,primitiveSeries,coeff_X_pow_mul,coeff_mk,Nat.add_assoc] using hs
  have start : ∑ n ∈ Finset.range (r+1), f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [f,primitiveSeries,coeff_X_pow_mul',ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hn)),zero_mul]
  simpa only [start,zero_add] using tail.sum_range_add

variable [TopologicalSpace A] [IsTopologicalAddGroup A]
variable [TopologicalSpace K] [IsTopologicalRing K]

omit [IsTopologicalRing K] in
private theorem hasSum_integral (ci : Continuous i) {G : A⟦X⟧} {r : ℕ}
    (D : IntegratedDifferential G r) (v : A) (hs : HasSum (fun j => D.term j*v^(j+r+1)) (D.value 0 v)) :
    HasSum (fun n => coeff n (integral (X^r*map i G)) * i v^n) (i (D.value 0 v)) := by
  have h := (sum_primitive D v hs).map i.toAddMonoidHom ci
  change HasSum (fun n => i (coeff n (primitiveSeries D)*v^n)) (i (D.value 0 v)) at h
  simpa only [primitive_map i D,coeff_map,map_mul,map_pow] using h

/-- The sums of the two composite power series, including at a unit parameter.
The two bounds needed here are the original integral primitive bounds. -/
theorem disk_sums (ci : Continuous i) (a π θ μ : K) (o d : A)
    (ha : a*π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -(i d))
    (S G : A⟦X⟧) (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C o*X^2)^5+C d*X^10)
    (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0) (v : A)
    (sd : HasSum (fun j => D.term j*v^(j+2+1)) (D.value 0 v))
    (si : HasSum (fun j => I.term j*v^(j+0+1)) (I.value 0 v)) :
    let t := chartParameter μ (i o-θ)
    let B := goodReciprocal a π
    HasSum (fun n => coeff n ((integral (X^2*B)).subst t) * i v^n) (μ^3*i (D.value 0 v)) ∧
    HasSum (fun n => coeff n ((integral B).subst t) * i v^n) (μ*(i (I.value 0 v)+(i o-θ)*i (D.value 0 v))) := by
  obtain ⟨p,q⟩ := integral_pullback a π θ μ (i o) (i d) ha hm ht (map i S) (map i G)
    (by rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,s0,map_one])
    (by rw [←map_mul,inv,map_one])
    (by simpa only [map_pow,map_add,map_mul,map_one,map_C,map_X] using congrArg (map i) square)
  have dsum := hasSum_integral i ci D v sd
  have isum := hasSum_integral i ci I v si
  simp only [pow_zero,one_mul] at isum
  constructor
  · rw [p,←map_pow]
    simpa only [coeff_C_mul,mul_assoc] using dsum.mul_left (μ^3)
  · rw [q]
    simpa only [coeff_C_mul,map_add,Pi.add_apply,add_mul,mul_assoc] using
      (isum.add (dsum.mul_left (i o-θ))).mul_left μ

end Values

section Octic
open SeventeenFiveCompletion SeventeenOcticPrimitives SeventeenRamifiedParameter
open scoped Topology
variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]

private theorem complete_octic : IsAdicComplete maximalIdeal R := by
  have eq : five.map (ι five)=maximalIdeal := by
    calc
      _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
      _ = _ := by rw [Set.image_singleton,map_ofNat]; rfl
  rw [←eq]
  exact AdicCompletion.isAdicComplete_self five five.fg_of_isNoetherianRing

/-- Specialization to the actual octic ring of the exponent-17 argument.
The sums on the left are the coefficients of the transported good-disk
series. The right sides use the same values as the signed sample calculation. -/
theorem octic_sums (i : R →+* K) (ci : Continuous i) (a π θ μ : K)
    (ha : a*π^4=5) (hm : μ^2=θ*π) (ht : θ^5= -i (curveConstant five))
    (S G : R⟦X⟧) (s0 : constantCoeff S=1) (inv : S*G=1)
    (square : S^2=(1+C origin*X^2)^5+C (curveConstant five)*X^10)
    (D : IntegratedDifferential G 2) (I : IntegratedDifferential G 0) (v : R) :
    let t := chartParameter μ (i origin-θ)
    let B := goodReciprocal a π
    HasSum (fun n => coeff n ((integral (X^2*B)).subst t) * i v^n) (μ^3*i (D.value 0 v)) ∧
    HasSum (fun n => coeff n ((integral B).subst t) * i v^n) (μ*(i (I.value 0 v)+(i origin-θ)*i (D.value 0 v))) := by
  let : CompleteSpace R := ((IsAdic.isAdicComplete_iff (I:=maximalIdeal) rfl).mp complete_octic).1
  have adic : ∀ U ∈ 𝓝 (0:R), ∃ n : ℕ, ∀ a : R, 5^n ∣ a → a∈U := by
    intro U hu
    obtain ⟨n,_,hn⟩ := maximalIdeal.hasBasis_nhds_zero_adic.mem_iff.mp hu
    exact ⟨n,fun a ha => hn (by simpa [maximalIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha)⟩
  apply disk_sums i ci a π θ μ origin (curveConstant five) ha hm ht S G s0 inv square D I v
  · simpa only [Nat.zero_mul,pow_zero,mul_one] using D.hasSum_value adic 0 v
  · simpa only [Nat.zero_mul,pow_zero,mul_one] using I.hasSum_value adic 0 v

end Octic
end
end Proofs.Beal.SeventeenAbelDiskPullback
