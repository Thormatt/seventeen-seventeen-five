module

public import Proofs.Beal.SeventeenGoodDiskAddition
public import Proofs.Beal.SeventeenMovingPointTrace
import Mathlib.Tactic

/-! # A signed addition step for two moving affine points -/

@[expose] public section
namespace Proofs.Beal.SeventeenMovingChart

open SeventeenReductionCharts SeventeenGoodDiskAddition PowerSeries
noncomputable section

variable {O : Type*} [CommRing O]

/-- The two affine points and the unit separation needed to interpolate them. -/
structure Pair (π : O) where
  x₁ : O
  y₁ : O
  x₂ : O
  y₂ : O
  on₁ : y₁^2=quintic 1 π x₁ 1
  on₂ : y₂^2=quintic 1 π x₂ 1
  sep : IsUnit (x₁-x₂)

/-- Coefficients of the line through the pair and of the cubic quotient. -/
structure Chord (π : O) (P : Pair π) where
  v₁ : O
  v₀ : O
  w₂ : O
  w₁ : O
  w₀ : O
  at₁ : line v₁ v₀ P.x₁=P.y₁
  at₂ : line v₁ v₀ P.x₂=P.y₂
  c₄ : w₂-(P.x₁+P.x₂)=π^3
  c₃ : w₁-(P.x₁+P.x₂)*w₂+P.x₁*P.x₂=2*π^2
  c₂ : w₀-(P.x₁+P.x₂)*w₁+P.x₁*P.x₂*w₂+v₁^2=2*π
  c₁ : -(P.x₁+P.x₂)*w₀+P.x₁*P.x₂*w₁+2*v₁*v₀=1
  c₀ : P.x₁*P.x₂*w₀+v₀^2=0

private theorem homogeneous (π x₁ x₂ v₁ v₀ w₂ w₁ w₀ z h : O)
    (e₄ : w₂-(x₁+x₂)=π^3) (e₃ : w₁-(x₁+x₂)*w₂+x₁*x₂=2*π^2)
    (e₂ : w₀-(x₁+x₂)*w₁+x₁*x₂*w₂+v₁^2=2*π) :
    (z-x₁*h)*(z-x₂*h)*(z^3+w₂*z^2*h+w₁*z*h^2+w₀*h^3)+h^3*(v₁*z+v₀*h)^2 =
      quintic 1 π z h + h^4*((-(x₁+x₂)*w₀+x₁*x₂*w₁+2*v₁*v₀-1)*z+
        (x₁*x₂*w₀+v₀^2)*h) := by
  unfold quintic
  linear_combination z^4*h*e₄+z^3*h^2*e₃+z^2*h^3*e₂

theorem chord_exists (π : O) (P : Pair π) : Nonempty (Chord π P) := by
  let d := P.sep.unit
  let v := (P.y₁-P.y₂)*(↑d⁻¹:O)
  let v₀ := P.y₁-v*P.x₁
  have dv : v*(P.x₁-P.x₂)=P.y₁-P.y₂ := by
    rw [←P.sep.unit_spec,mul_assoc]
    simp [d]
  have l₁ : line v v₀ P.x₁=P.y₁ := by unfold line v₀; ring
  have l₂ : line v v₀ P.x₂=P.y₂ := by unfold line v₀; linear_combination -dv
  let w₂ := π^3+(P.x₁+P.x₂)
  let w₁ := 2*π^2+(P.x₁+P.x₂)*w₂-P.x₁*P.x₂
  let w₀ := 2*π+(P.x₁+P.x₂)*w₁-P.x₁*P.x₂*w₂-v^2
  have e₄ : w₂-(P.x₁+P.x₂)=π^3 := by unfold w₂; ring
  have e₃ : w₁-(P.x₁+P.x₂)*w₂+P.x₁*P.x₂=2*π^2 := by unfold w₁; ring
  have e₂ : w₀-(P.x₁+P.x₂)*w₁+P.x₁*P.x₂*w₂+v^2=2*π := by unfold w₀; ring
  let a := -(P.x₁+P.x₂)*w₀+P.x₁*P.x₂*w₁+2*v*v₀-1
  let b := P.x₁*P.x₂*w₀+v₀^2
  have at_root (x y : O) (hx : (x-P.x₁)*(x-P.x₂)=0)
      (hy : line v v₀ x=y) (on : y^2=quintic 1 π x 1) : a*x+b=0 := by
    have e := homogeneous π P.x₁ P.x₂ v v₀ w₂ w₁ w₀ x 1 e₄ e₃ e₂
    simp only [mul_one,one_pow,one_mul,hx,zero_mul,zero_add] at e
    rw [←on] at e
    change v*x+v₀=y at hy
    rw [hy] at e
    change y^2=y^2+(a*x+b) at e
    exact (add_eq_left.mp e.symm)
  have h₁ := at_root _ _ (by simp) l₁ P.on₁
  have h₂ := at_root _ _ (by simp) l₂ P.on₂
  have ha : a=0 := P.sep.mul_left_cancel (by rw [mul_zero]; linear_combination h₁-h₂)
  have hb : b=0 := by simpa only [ha,zero_mul,zero_add] using h₁
  exact ⟨⟨v,v₀,w₂,w₁,w₀,l₁,l₂,e₄,e₃,e₂,sub_eq_zero.mp ha,hb⟩⟩

/-- The factorization is homogeneous, so its reversed evaluation at infinity
requires no division by the parameter. It also holds after changing rings. -/
theorem Chord.factor {π : O} {P : Pair π} (D : Chord π P)
    {A : Type*} [CommRing A] (i : O →+* A) (z h : A) :
    quintic 1 (i π) z h=(z-i P.x₁*h)*(z-i P.x₂*h)*
      (z^3+i D.w₂*z^2*h+i D.w₁*z*h^2+i D.w₀*h^3)+h^3*(i D.v₁*z+i D.v₀*h)^2 := by
  have e₄ := congrArg i D.c₄
  have e₃ := congrArg i D.c₃
  have e₂ := congrArg i D.c₂
  have e₁ := congrArg i D.c₁
  have e₀ := congrArg i D.c₀
  simp only [map_sub,map_add,map_mul,map_neg,map_pow,map_one,map_zero,map_ofNat] at e₄ e₃ e₂ e₁ e₀
  simpa only [e₁,e₀,sub_self,zero_mul,add_zero,mul_zero] using
    (homogeneous (i π) (i P.x₁) (i P.x₂) (i D.v₁) (i D.v₀) (i D.w₂) (i D.w₁) (i D.w₀) z h e₄ e₃ e₂).symm

/-- The coefficients of s times the interpolating quadratic. All five signed
point equations are regular at s=0. -/
structure Step {π : O} (P Q : Pair π) (s S : O) where
  n₂ : O
  n₁ : O
  n₀ : O
  infinity : n₂+n₁*s^2+n₀*s^4=S
  old₁ : n₂*P.x₁^2+n₁*P.x₁+n₀=s*P.y₁
  old₂ : n₂*P.x₂^2+n₁*P.x₂+n₀=s*P.y₂
  new₁ : n₂*Q.x₁^2+n₁*Q.x₁+n₀= -(s*Q.y₁)
  new₂ : n₂*Q.x₂^2+n₁*Q.x₂+n₀= -(s*Q.y₂)

/-- The exact preservation of all four constant coordinates. -/
structure SameCenter {π : O⟦X⟧} (P Q : Pair π) : Prop where
  x₁ : constantCoeff Q.x₁=constantCoeff P.x₁
  y₁ : constantCoeff Q.y₁=constantCoeff P.y₁
  x₂ : constantCoeff Q.x₂=constantCoeff P.x₂
  y₂ : constantCoeff Q.y₂=constantCoeff P.y₂

private theorem lift_root (b c : O⟦X⟧) (q : O)
    (hq : quad (constantCoeff b) (constantCoeff c) q=0)
    (simple : IsUnit (2*q+constantCoeff b)) :
    ∃ r : O⟦X⟧, constantCoeff r=q ∧ quad b c r=0 := by
  let J : Ideal O⟦X⟧ := Ideal.span {X}
  let p : Polynomial O⟦X⟧ := Polynomial.X^2+(Polynomial.C b*Polynomial.X+Polynomial.C c)
  have mon : p.Monic := Polynomial.monic_X_pow_add (by compute_degree; norm_num)
  have root : p.eval (C q) ∈ J := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    simpa [p,quad,add_assoc] using hq
  have der : IsUnit (p.derivative.eval (C q)) := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [p,Polynomial.derivative_X_pow,one_add_one_eq_two,map_ofNat] using simple
  obtain ⟨r,hr,cc⟩ := HenselianRing.is_henselian p mon (C q) root (der.map (Ideal.Quotient.mk J))
  rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at cc
  exact ⟨r,cc,by simpa [p,Polynomial.IsRoot.def,quad,add_assoc] using hr⟩

private theorem make_slope {π : O⟦X⟧} (P : Pair π) (D : Chord π P) (s S : O⟦X⟧)
    (hz : constantCoeff s=0) (hs : constantCoeff S=1) :
    ∃ A : O⟦X⟧ˣ, constantCoeff (A:O⟦X⟧)=1 ∧
      (A:O⟦X⟧)*((1-P.x₁*s^2)*(1-P.x₂*s^2))=S-s^3*(D.v₁+s^2*D.v₀) := by
  let U := (1-P.x₁*s^2)*(1-P.x₂*s^2)
  have hu : constantCoeff U=1 := by simp [U,hz]
  let d := (isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)).unit
  let a := (S-s^3*(D.v₁+s^2*D.v₀))*(↑d⁻¹:O⟦X⟧)
  have slope : a*U=S-s^3*(D.v₁+s^2*D.v₀) := by
    change (_*(↑d⁻¹:O⟦X⟧))*(d:O⟦X⟧)=_
    rw [mul_assoc,d.inv_mul,mul_one]
  have ca := congrArg constantCoeff slope
  simp only [map_mul,hu,mul_one,map_sub,map_pow,hz,zero_pow (by decide : 3≠0),
    zero_mul,sub_zero,hs] at ca
  let u := (isUnit_iff_constantCoeff.mpr (ca ▸ isUnit_one)).unit
  exact ⟨u,ca,slope⟩

private theorem reverse_eq {π : O} (P : Pair π) (D : Chord π P) (s S A : O)
    (hu : IsUnit ((1-P.x₁*s^2)*(1-P.x₂*s^2)))
    (hs : S^2=quintic 1 π 1 (s^2))
    (slope : A*((1-P.x₁*s^2)*(1-P.x₂*s^2))=S-s^3*(D.v₁+s^2*D.v₀)) :
    1+D.w₂*s^2+D.w₁*s^4+D.w₀*s^6-
      2*s^3*A*(D.v₁+s^2*D.v₀)-A^2*(1+(-(P.x₁+P.x₂))*s^2+(P.x₁*P.x₂)*s^4)=0 := by
  let U := (1-P.x₁*s^2)*(1-P.x₂*s^2)
  let V := D.v₁+s^2*D.v₀
  let W := 1+D.w₂*s^2+D.w₁*s^4+D.w₀*s^6
  have ec := D.factor (RingHom.id O) 1 (s^2)
  simp only [RingHom.id_apply,one_pow,mul_one] at ec
  have e : S^2=U*W+s^6*V^2 := by rw [hs,ec]; dsimp [U,V,W]; ring
  have r := reversed_root s A S U V W hu e slope
  dsimp only [U,V,W] at r
  linear_combination r

/-- Starting from any moving pair with unit abscissa difference, add one
signed infinity-disk point. The result is another pair of the same type with
the same four center coordinates, ready for another addition. -/
theorem move {π : O⟦X⟧} (P : Pair π) (s S : O⟦X⟧)
    (hz : constantCoeff s=0) (hs : constantCoeff S=1) (on : S^2=quintic 1 π 1 (s^2)) :
    ∃ Q : Pair π, SameCenter P Q ∧ Nonempty (Step P Q s S) := by
  obtain ⟨D⟩ := chord_exists π P
  obtain ⟨A,ac,slope⟩ := make_slope P D s S hz hs
  let b := -(P.x₁+P.x₂)
  let c := P.x₁*P.x₂
  let c' := nextConst s (A:O⟦X⟧) c D.v₀ D.w₀
  let b' := nextLinear s (A:O⟦X⟧) b D.v₁ D.w₁ c'
  have cc : constantCoeff c'=constantCoeff P.x₁*constantCoeff P.x₂ := by simp [c',c,nextConst,hz,ac]
  have cb : constantCoeff b'= -(constantCoeff P.x₁+constantCoeff P.x₂) := by simp [b',b,nextLinear,hz,ac]
  have sep := P.sep.map PowerSeries.constantCoeff
  rw [map_sub] at sep
  obtain ⟨r₁,k₁,h₁⟩ := lift_root b' c' (constantCoeff P.x₁) (by rw [cb,cc]; unfold quad; ring)
    (by rw [cb,show 2*constantCoeff P.x₁+ -(constantCoeff P.x₁+constantCoeff P.x₂)=
          constantCoeff P.x₁-constantCoeff P.x₂ by ring]; exact sep)
  obtain ⟨r₂,k₂,h₂⟩ := lift_root b' c' (constantCoeff P.x₂) (by rw [cb,cc]; unfold quad; ring)
    (by rw [cb,show 2*constantCoeff P.x₂+ -(constantCoeff P.x₁+constantCoeff P.x₂)=
          -(constantCoeff P.x₁-constantCoeff P.x₂) by ring]; exact sep.neg)
  have ru : IsUnit ((1-P.x₁*s^2)*(1-P.x₂*s^2)) := isUnit_iff_constantCoeff.mpr (by simp [hz])
  have rev := reverse_eq P D s S A ru on slope
  let V := line D.v₁ D.v₀
  let W := cubic D.w₂ D.w₁ D.w₀
  let Y (r : O⟦X⟧) := V r-s*W r*(↑A⁻¹:O⟦X⟧)
  have signed (r : O⟦X⟧) (hr : quad b' c' r=0) :
      s*Y r= -(s*V r+(A:O⟦X⟧)*quad b c r) ∧ (Y r)^2=quintic 1 π r 1 := by
    have fac := residual_factor s (A:O⟦X⟧) b c D.v₁ D.v₀ D.w₂ D.w₁ D.w₀ r rev
    change _=(s^2*r-1)*quad b' c' r at fac
    rw [hr,mul_zero] at fac
    apply residual_ordinate s A _ _ _ _ _ fac
    have e := D.factor (RingHom.id _) r 1
    simp only [RingHom.id_apply,one_pow,mul_one,one_mul] at e
    rw [e]
    unfold b c quad line cubic
    ring
  have pos₁ := signed r₁ h₁
  have pos₂ := signed r₂ h₂
  let Q : Pair π := ⟨r₁,Y r₁,r₂,Y r₂,pos₁.2,pos₂.2,
    isUnit_iff_constantCoeff.mpr (by rwa [map_sub,k₁,k₂])⟩
  have center (r x : O⟦X⟧) (h : constantCoeff r=constantCoeff x) :
      constantCoeff (Y r)=constantCoeff (V x) := by simp [Y,V,line,hz,h]
  have m₁ := center _ _ k₁
  have m₂ := center _ _ k₂
  change _=constantCoeff (line D.v₁ D.v₀ _) at m₁ m₂
  rw [D.at₁] at m₁
  rw [D.at₂] at m₂
  let A' : O⟦X⟧ := A
  let n₁ := A'*b+s*D.v₁
  let n₀ := A'*c+s*D.v₀
  have num (x : O⟦X⟧) : A'*x^2+n₁*x+n₀=s*V x+A'*quad b c x := by
    unfold n₁ n₀ V line quad; ring
  refine ⟨Q,⟨k₁,m₁,k₂,m₂⟩,⟨⟨A',n₁,n₀,?_,?_,?_,?_,?_⟩⟩⟩
  · unfold n₁ n₀ A' b c
    linear_combination slope
  · rw [num,show V P.x₁=P.y₁ from D.at₁]
    unfold quad b c; ring
  · rw [num,show V P.x₂=P.y₂ from D.at₂]
    unfold quad b c; ring
  · change _= -(s*Y r₁)
    rw [num,pos₁.1,neg_neg]
  · change _= -(s*Y r₂)
    rw [num,pos₂.1,neg_neg]

section Field
open Polynomial
variable {k : Type*} [Field k]

private theorem quintic_split (p : k) (L : k[X]) (ld : L.natDegree≤2)
    (x : Fin 5 → k) (inj : Function.Injective x)
    (on : ∀ i, (L.eval (x i))^2=quintic 1 p (x i) 1) :
    quintic 1 (Polynomial.C p) Polynomial.X 1-L^2=Lagrange.nodal Finset.univ x := by
  let R : k[X] := Polynomial.C p^3*Polynomial.X^4+
    2*Polynomial.C p^2*Polynomial.X^3+2*Polynomial.C p*Polynomial.X^2+Polynomial.X-L^2
  have dL : (L^2).natDegree≤4 := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 ld)
  have rdeg : R.natDegree<5 := by
    unfold R
    compute_degree
    omega
  have rd : R.degree<5 := degree_le_natDegree.trans_lt (by exact_mod_cast rdeg)
  have eq : quintic 1 (Polynomial.C p) Polynomial.X 1-L^2=Polynomial.X^5+R := by
    unfold quintic R; ring
  have leading : R.degree<(Polynomial.X^5:k[X]).degree := by simpa using rd
  have degree : (Polynomial.X^5+R).degree=5 := by rw [degree_add_eq_left_of_degree_lt leading]; simp
  rw [eq]
  apply eq_of_degree_le_of_eval_index_eq Finset.univ inj.injOn
  · simp [degree]
  · simp [Lagrange.degree_nodal,degree]
  · rw [(monic_X_pow_add rd).leadingCoeff,(Lagrange.nodal_monic (s:=Finset.univ) (v:=x)).leadingCoeff]
  · intro i hi
    rw [←eq,Lagrange.eval_nodal_at_node hi]
    simpa only [quintic,eval_sub,eval_pow,eval_add,eval_mul,eval_one,eval_X,eval_C,
      eval_ofNat,sub_eq_zero] using (on i).symm

/-- Five signed intersection coordinates in the field; positions 3 and 4
are the conjugates of the new ordinary pair. -/
structure Fiber (π : k) (x y : Fin 5 → k) where
  poly : k[X]
  degree : poly.natDegree≤2
  injective : Function.Injective x
  value : ∀ j, poly.eval (x j)=y j
  regular : ∀ j, 2*y j≠0
  onCurve : ∀ j, (y j)^2=quintic 1 π (x j) 1
  split : quintic 1 (Polynomial.C π) Polynomial.X 1-poly^2=Lagrange.nodal Finset.univ x

def nodes {π : O} (i : O →+* k) (P Q : Pair π) (s : O) : Fin 5 → k :=
  ![i P.x₁,i P.x₂,(i s)⁻¹^2,i Q.x₁,i Q.x₂]

def values {π : O} (i : O →+* k) (P Q : Pair π) (s S : O) : Fin 5 → k :=
  ![i P.y₁,i P.y₂,i S/(i s)^5,-i Q.y₁,-i Q.y₂]

private theorem infinity_curve (p t v : k) (nt : t≠0) (eq : v^2=quintic 1 p 1 (t^2)) :
    (v/t^5)^2=quintic 1 p (t⁻¹^2) 1 := by
  rw [div_pow,eq]
  unfold quintic
  field_simp [nt]

private theorem unit_image_ne (i : O⟦X⟧ →+* k) {a : O⟦X⟧}
    (u : IsUnit (constantCoeff a)) : i a≠0 :=
  ((PowerSeries.isUnit_iff_constantCoeff.mpr u).map i).ne_zero

/-- The unscaled quadratic and all five distinct simple intersections exist
after any field specialization in which the infinity parameter is nonzero.
This applies both to the formal fraction field and to numerical evaluation. -/
theorem Step.fiber {π s S : O⟦X⟧} {P Q : Pair π} (T : Step P Q s S)
    (cent : SameCenter P Q) (hz : constantCoeff s=0) (ss : constantCoeff S=1)
    (on : S^2=quintic 1 π 1 (s^2))
    (u₁ : IsUnit (2*constantCoeff P.y₁)) (u₂ : IsUnit (2*constantCoeff P.y₂))
    (i : O⟦X⟧ →+* k) (hn : i s≠0) : Nonempty (Fiber (i π) (nodes i P Q s) (values i P Q s S)) := by
  let t := i s
  let L : k[X] := Polynomial.C t⁻¹*(Polynomial.C (i T.n₂)*Polynomial.X^2+
    Polynomial.C (i T.n₁)*Polynomial.X+Polynomial.C (i T.n₀))
  have ld : L.natDegree≤2 := by unfold L; compute_degree
  have eval (z : k) : L.eval z=(i T.n₂*z^2+i T.n₁*z+i T.n₀)/t := by
    simp [L,div_eq_inv_mul]
  have mapped {a b : O⟦X⟧} (e : T.n₂*a^2+T.n₁*a+T.n₀=b) :
      L.eval (i a)=i b/t := by rw [eval,←e]; simp
  have val : ∀ j, L.eval (nodes i P Q s j)=values i P Q s S j := by
    have e := congrArg i T.infinity
    simp only [map_add,map_pow,map_mul] at e
    intro j
    fin_cases j
    · change L.eval (i P.x₁)=i P.y₁
      rw [mapped T.old₁,map_mul]; change t*_/t=_; field_simp [show t≠0 from hn]
    · change L.eval (i P.x₂)=i P.y₂
      rw [mapped T.old₂,map_mul]; change t*_/t=_; field_simp [show t≠0 from hn]
    · change L.eval (t⁻¹^2)=i S/t^5
      rw [eval,←e]
      change _=(i T.n₂+i T.n₁*t^2+i T.n₀*t^4)/t^5
      field_simp [show t≠0 from hn]
    · change L.eval (i Q.x₁)= -i Q.y₁
      rw [mapped T.new₁,map_neg,map_mul]; change -(t*_)/t=_; field_simp [show t≠0 from hn]
    · change L.eval (i Q.x₂)= -i Q.y₂
      rw [mapped T.new₂,map_neg,map_mul]; change -(t*_)/t=_; field_simp [show t≠0 from hn]
  have on_map {x y : O⟦X⟧} (h : y^2=quintic 1 π x 1) : (i y)^2=quintic 1 (i π) (i x) 1 := by
    simpa only [quintic,map_pow,map_add,map_mul,map_ofNat,map_one] using congrArg i h
  have ys : ∀ j, (values i P Q s S j)^2=quintic 1 (i π) (nodes i P Q s j) 1 := by
    intro j
    fin_cases j
    · exact on_map P.on₁
    · exact on_map P.on₂
    · apply infinity_curve _ _ _ hn
      simpa only [quintic,map_pow,map_mul,map_add,map_one,map_ofNat] using congrArg i on
    · change (-i Q.y₁)^2=quintic 1 (i π) (i Q.x₁) 1
      rw [neg_sq]; exact on_map Q.on₁
    · change (-i Q.y₂)^2=quintic 1 (i π) (i Q.x₂) 1
      rw [neg_sq]; exact on_map Q.on₂
  have away (z : O⟦X⟧) : i z≠t⁻¹^2 := by
    have nz := unit_image_ne i (a:=1-s^2*z) (by simp [hz])
    rw [map_sub,map_one,map_mul,map_pow] at nz
    intro bad
    apply nz
    change 1-t^2*i z=0
    rw [bad]; field_simp [show t≠0 from hn]; ring
  have xsep {a b : O⟦X⟧} (h : IsUnit (constantCoeff a-constantCoeff b)) : i a≠i b := by
    apply sub_ne_zero.mp
    rw [←map_sub]; apply unit_image_ne; rwa [map_sub]
  have ep := P.sep.map PowerSeries.constantCoeff
  rw [map_sub] at ep
  have a₁₂ := xsep ep
  have b₁₂ := sub_ne_zero.mp (by simpa only [map_sub] using (Q.sep.map i).ne_zero)
  have a₁b₂ : i P.x₁≠i Q.x₂ := xsep (by rwa [cent.x₂])
  have b₁a₂ : i Q.x₁≠i P.x₂ := xsep (by rwa [cent.x₁])
  have same {a b y z : O⟦X⟧} (old : L.eval (i a)=i y) (new : L.eval (i b)= -i z)
      (eq : constantCoeff z=constantCoeff y) (unit : IsUnit (2*constantCoeff y)) : i a≠i b := by
    intro bad
    have nz := unit_image_ne i (a:=y+z) (by rwa [map_add,eq,←two_mul])
    apply nz
    rw [map_add,←old,bad,new,neg_add_cancel]
  have ab₁ := same (val 0) (val 3) cent.y₁ u₁
  have ab₂ := same (val 1) (val 4) cent.y₂ u₂
  have inj : Function.Injective (nodes i P Q s) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      dsimp only [nodes] at h
      first | exact False.elim (a₁₂ h) | exact False.elim (a₁₂ h.symm)
            | exact False.elim (b₁₂ h) | exact False.elim (b₁₂ h.symm)
            | exact False.elim (a₁b₂ h) | exact False.elim (a₁b₂ h.symm)
            | exact False.elim (b₁a₂ h) | exact False.elim (b₁a₂ h.symm)
            | exact False.elim (ab₁ h) | exact False.elim (ab₁ h.symm)
            | exact False.elim (ab₂ h) | exact False.elim (ab₂ h.symm)
            | exact False.elim (away _ h) | exact False.elim (away _ h.symm)
  have reg {y : O⟦X⟧} (hy : IsUnit (2*constantCoeff y)) : 2*i y≠0 := by
    simpa only [map_mul,map_ofNat] using unit_image_ne i (a:=2*y) (by simpa only [map_mul,map_ofNat] using hy)
  have regs : ∀ j, 2*values i P Q s S j≠0 := by
    have two := left_ne_zero_of_mul (reg u₁)
    have ns := unit_image_ne i (a:=S) (ss ▸ isUnit_one)
    intro j
    fin_cases j
    · exact reg u₁
    · exact reg u₂
    · exact mul_ne_zero two (div_ne_zero ns (pow_ne_zero _ hn))
    · change 2*(-i Q.y₁)≠0
      rw [mul_neg,neg_ne_zero]; exact reg (cent.y₁ ▸ u₁)
    · change 2*(-i Q.y₂)≠0
      rw [mul_neg,neg_ne_zero]; exact reg (cent.y₂ ▸ u₂)
  exact ⟨⟨L,ld,inj,val,regs,ys,quintic_split _ L ld _ inj (fun j => (val j) ▸ ys j)⟩⟩

/-- The contributions of the pole at infinity are regular in the signed
parameter, including their signs. -/
private theorem infinity_forms [Differential k] [CharZero k] (t v : k)
    (nt : t≠0) (nv : v≠0) :
    Differential.deriv (t⁻¹^2)/(2*(v/t^5))= -(t^2*Differential.deriv t/v) ∧
    t⁻¹^2*(Differential.deriv (t⁻¹^2)/(2*(v/t^5)))= -(Differential.deriv t/v) := by
  have d : Differential.deriv (t⁻¹^2)= -(2*Differential.deriv t/t^3) := by
    rw [pow_two,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp [nt]
    ring
  rw [d]
  constructor <;> field_simp [nt,nv]

/-- A signed step transports the two regular differentials, with both old
points allowed to move. The rightmost terms are the contributions at infinity. -/
theorem Step.transport [Differential k] [CharZero k] {π s S : O⟦X⟧} {P Q : Pair π}
    (T : Step P Q s S) (cent : SameCenter P Q) (hz : constantCoeff s=0)
    (ss : constantCoeff S=1) (on : S^2=quintic 1 π 1 (s^2))
    (u₁ : IsUnit (2*constantCoeff P.y₁)) (u₂ : IsUnit (2*constantCoeff P.y₂))
    (i : O⟦X⟧ →+* k) (hn : i s≠0) (fixed : Differential.deriv (i π)=0) :
    let ω := fun x y : O⟦X⟧ => Differential.deriv (i x)/(2*i y)
    (ω Q.x₁ Q.y₁+ω Q.x₂ Q.y₂=ω P.x₁ P.y₁+ω P.x₂ P.y₂-(i s)^2*Differential.deriv (i s)/i S) ∧
    (i Q.x₁*ω Q.x₁ Q.y₁+i Q.x₂*ω Q.x₂ Q.y₂=
      i P.x₁*ω P.x₁ P.y₁+i P.x₂*ω P.x₂ P.y₂-Differential.deriv (i s)/i S) := by
  intro ω
  obtain ⟨F⟩ := T.fiber cent hz ss on u₁ u₂ i hn
  have deg : F.poly.degree≤2 := natDegree_le_iff_degree_le.mp F.degree
  obtain ⟨d₀,d₁⟩ := SeventeenMovingPointTrace.good_model_trace (i π) fixed F.poly _ F.injective deg F.split
    (fun j => (F.value j) ▸ F.regular j)
  simp_rw [F.value] at d₀ d₁
  have inf := infinity_forms (i s) (i S) hn (unit_image_ne i (a:=S) (ss ▸ isUnit_one))
  simp only [inv_pow] at inf
  simp [Fin.sum_univ_succ,nodes,values,mul_neg,div_neg] at d₀ d₁
  rw [inf.1] at d₀
  rw [inf.2] at d₁
  dsimp only [ω]
  constructor
  · linear_combination -d₀
  · linear_combination -d₁

end Field

end
end Proofs.Beal.SeventeenMovingChart
