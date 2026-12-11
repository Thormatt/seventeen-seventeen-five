module

public import Proofs.Beal.SeventeenIntegralTrace
public import Proofs.Beal.SeventeenOrdinaryPrimitives

/-! # Integrating a moving addition in its two ordinary disks -/

@[expose] public section
namespace Proofs.Beal.SeventeenIntegratedAddition

open PowerSeries SeventeenMovingChart SeventeenIntegralTrace SeventeenOrdinaryPrimitives
open SeventeenAbelDiskPullback SeventeenReductionCharts
noncomputable section
variable {O K : Type*} [CommRing O] [Field K] [CharZero K]

/-- The two fixed branches in which all the moving pairs are represented. -/
structure Frame (p : O) where
  q₁ : O
  y₁ : O
  q₂ : O
  y₂ : O
  first : Branch p q₁ y₁
  second : Branch p q₂ y₂
  sep : IsUnit (q₁-q₂)

/-- Both signed coordinates specialize at T=0 to the specified frame. -/
structure Centered {p : O} (F : Frame p) (P : Pair (C p)) : Prop where
  x₁ : constantCoeff P.x₁=F.q₁
  y₁ : constantCoeff P.y₁=F.y₁
  x₂ : constantCoeff P.x₂=F.q₂
  y₂ : constantCoeff P.y₂=F.y₂

theorem Centered.next {p : O} {F : Frame p} {P Q : Pair (C p)}
    (a : Centered F P) (h : SameCenter P Q) : Centered F Q :=
  ⟨h.x₁.trans a.x₁,h.y₁.trans a.y₁,h.x₂.trans a.x₂,h.y₂.trans a.y₂⟩

private theorem branch_unit {p q y : O} (B : Branch p q y) : IsUnit (2*y) := by
  have e := congrArg constantCoeff B.reciprocal
  simp only [map_mul,map_ofNat,map_one,B.center] at e
  exact isUnit_iff_exists_inv.mpr ⟨_,e⟩

private theorem branch_center {p q y : O} (B : Branch p q y) : y^2=quintic 1 p q 1 := by
  simpa only [quintic,map_pow,map_mul,map_ofNat,map_add,map_one,constantCoeff_C,
    constantCoeff_X,add_zero,B.center] using congrArg constantCoeff B.curve

/-- The constant signed pair provides the initial point for an iteration. -/
def Frame.start {p : O} (F : Frame p) : Pair (C p) where
  x₁ := C F.q₁
  x₂ := C F.q₂
  y₁ := C F.y₁
  y₂ := C F.y₂
  on₁ := by simpa only [quintic,map_mul,map_add,map_pow,map_one,map_ofNat] using congrArg C (branch_center F.first)
  on₂ := by simpa only [quintic,map_mul,map_add,map_pow,map_one,map_ofNat] using congrArg C (branch_center F.second)
  sep := by simpa only [map_sub] using F.sep.map C

theorem Frame.centered_start {p : O} (F : Frame p) : Centered F F.start :=
  ⟨constantCoeff_C _,constantCoeff_C _,constantCoeff_C _,constantCoeff_C _⟩

def offset (q : O) (x : O⟦X⟧) := x-C q

private theorem offset_zero {q : O} {x : O⟦X⟧} (hx : constantCoeff x=q) :
    constantCoeff (offset q x)=0 := by simp [offset,hx]

/-- The formal Hensel ordinate agrees with the signed moving ordinate at the
displacement. The two roots have unit sum on this branch. -/
theorem branch_at_offset {p q y : O} (B : Branch p q y) (x Y : O⟦X⟧)
    (cx : constantCoeff x=q) (cy : constantCoeff Y=y) (curve : Y^2=quintic 1 (C p) x 1) :
    B.ordinate.subst (offset q x)=Y ∧ (2*Y)*B.density.subst (offset q x)=1 := by
  let z := offset q x
  have z0 := offset_zero cx
  let h := substAlgHom (R:=O) (HasSubst.of_constantCoeff_zero' z0)
  have hx : h X=z := substAlgHom_X _
  have hc (v : O) : h (C v)=C v := by simp only [h,coe_substAlgHom,subst_C]; rfl
  have e := congrArg h B.curve
  simp only [map_pow,quintic,map_add,map_mul,map_one,map_ofNat,hc,hx] at e
  have sum : C q+z=x := by unfold z offset; abel
  rw [sum] at e
  have sq : (h B.ordinate)^2=Y^2 := e.trans curve.symm
  have base : constantCoeff (h B.ordinate)=y :=
    by rw [show h B.ordinate=B.ordinate.subst z by simp only [h,coe_substAlgHom,z],
      show constantCoeff (B.ordinate.subst z)=constantCoeff B.ordinate from constantCoeff_subst_of_constantCoeff_zero z0 B.ordinate,B.center]
  have unit : IsUnit (h B.ordinate+Y) := isUnit_iff_constantCoeff.mpr (by
    rw [map_add,base,cy,←two_mul]; exact branch_unit B)
  have same : h B.ordinate=Y := sub_eq_zero.mp (unit.mul_left_cancel (by rw [mul_zero]; linear_combination sq))
  have r := congrArg h B.reciprocal
  simp only [map_mul,map_ofNat,map_one,same] at r
  simpa only [h,coe_substAlgHom,z] using And.intro same r

/-- Primitive of an integral density after changing coefficients and pulling
back by a displacement with vanishing constant coefficient. -/
def arc (i : O →+* K) (A w : O⟦X⟧) : K⟦X⟧ := (integral (map i A)).subst (map i w)

omit [CharZero K] in
private theorem cc_map (i : O →+* K) (w : O⟦X⟧) :
    constantCoeff (map i w)=i (constantCoeff w) := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]

omit [CharZero K] in
private theorem deriv_map (i : O →+* K) (w : O⟦X⟧) :
    derivative (map i w)=map i (derivative w) := by
  ext n
  rw [coeff_derivative,coeff_map,coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

theorem arc_derivative (i : O →+* K) (A w : O⟦X⟧) (hz : constantCoeff w=0) :
    derivative (arc i A w)=map i (A.subst w*derivative w) := by
  have h : constantCoeff (map i w)=0 := by rw [cc_map,hz,map_zero]
  rw [arc,derivative_subst (HasSubst.of_constantCoeff_zero' h),integral_derivative,deriv_map,
    map_mul]
  congr 1
  exact (map_subst (h:=i) (HasSubst.of_constantCoeff_zero' hz) A).symm

omit [CharZero K] in
theorem arc_zero (i : O →+* K) (A w : O⟦X⟧) (hz : constantCoeff w=0) :
    constantCoeff (arc i A w)=0 := by
  have h : constantCoeff (map i w)=0 := by rw [cc_map,hz,map_zero]
  unfold arc
  rw [show constantCoeff ((integral (map i A)).subst (map i w))=constantCoeff (integral (map i A)) from
    constantCoeff_subst_of_constantCoeff_zero h _,integral_zero]

/-- m=0 gives the primitive of dx/(2y) and m=1 gives that of x dx/(2y). -/
def diskSum {p : O} (F : Frame p) (i : O →+* K) (P : Pair (C p)) (m : ℕ) : K⟦X⟧ :=
  arc i ((C F.q₁+X)^m*F.first.density) (offset F.q₁ P.x₁)+
  arc i ((C F.q₂+X)^m*F.second.density) (offset F.q₂ P.x₂)

omit [CharZero K] in
theorem diskSum_zero {p : O} {F : Frame p} (i : O →+* K) {P : Pair (C p)} (c : Centered F P) (m : ℕ) :
    constantCoeff (diskSum F i P m)=0 := by
  rw [diskSum,map_add,arc_zero _ _ _ (offset_zero c.x₁),arc_zero _ _ _ (offset_zero c.x₂),add_zero]

private theorem one_derivative {p q y : O} (i : O →+* K) (B : Branch p q y) (m : ℕ)
    (x Y a : O⟦X⟧) (cx : constantCoeff x=q) (cy : constantCoeff Y=y)
    (curve : Y^2=quintic 1 (C p) x 1) (speed : (2*Y)*a=derivative x) :
    derivative (arc i ((C q+X)^m*B.density) (offset q x))=map i (x^m*a) := by
  let z := offset q x
  have zh := HasSubst.of_constantCoeff_zero' (offset_zero cx)
  have h := (branch_at_offset B x Y cx cy curve).2
  have mult : B.density.subst z*derivative x=a := by
    rw [←speed,←mul_assoc,mul_comm _ (2*Y),h,one_mul]
  rw [arc_derivative _ _ _ (offset_zero cx),subst_mul zh,subst_pow zh,subst_add zh,subst_C,subst_X zh]
  change map i ((C q+z)^m*B.density.subst z*derivative (x-C q))=_
  rw [map_sub,derivative_C,sub_zero,mul_assoc,mult,show C q+z=x by unfold z offset; abel]

theorem diskSum_derivative {p : O} {F : Frame p} (i : O →+* K) {P : Pair (C p)}
    (c : Centered F P) (U : Speeds P) (m : ℕ) :
    derivative (diskSum F i P m)=map i (P.x₁^m*U.a+P.x₂^m*U.b) := by
  rw [diskSum,map_add,one_derivative i _ m _ _ _ c.x₁ c.y₁ P.on₁ U.left,
    one_derivative i _ m _ _ _ c.x₂ c.y₂ P.on₂ U.right,map_add]

/-- The chosen reciprocal ordinate near infinity, with coefficients in O. -/
structure InfinityBranch (p : O) where
  density : O⟦X⟧
  center : constantCoeff density=1
  square : density^2*quintic 1 (C p) 1 (X^2)=1

theorem InfinityBranch.at_parameter {p : O} (H : InfinityBranch p) (s : O⟦X⟧) (z : constantCoeff s=0) :
    ∃ S : O⟦X⟧, constantCoeff S=1 ∧ S^2=quintic 1 (C p) 1 (s^2) ∧ S*H.density.subst s=1 := by
  let h := substAlgHom (R:=O) (HasSubst.of_constantCoeff_zero' z)
  let b := h H.density
  have b0 : constantCoeff b=1 := by
    rw [show b=H.density.subst s by simp only [b,h,coe_substAlgHom],
      show constantCoeff (H.density.subst s)=constantCoeff H.density from constantCoeff_subst_of_constantCoeff_zero z _,H.center]
  have u := isUnit_iff_constantCoeff.mpr (b0 ▸ isUnit_one)
  let S : O⟦X⟧ := ↑u.unit⁻¹
  have inv : S*b=1 := u.unit.inv_mul
  have e := congrArg h H.square
  have hx : h X=s := substAlgHom_X _
  have hp : h (C p)=C p := by simp only [h,coe_substAlgHom,subst_C]; rfl
  simp only [quintic,map_pow,map_add,map_mul,map_one,map_ofNat,hx,hp] at e
  change b^2*quintic 1 (C p) 1 (s^2)=1 at e
  refine ⟨S,?_,?_,by simpa only [b,h,coe_substAlgHom] using inv⟩
  · simpa only [map_mul,b0,mul_one,map_one] using congrArg constantCoeff inv
  · calc S^2 = S^2*(b^2*quintic 1 (C p) 1 (s^2)) := by rw [e,mul_one]
         _ = quintic 1 (C p) 1 (s^2) := by rw [←mul_assoc,←mul_pow,inv,one_pow,one_mul]

theorem InfinityBranch.map_density {p : O} (H : InfinityBranch p) (i : O →+* K) :
    map i H.density=goodReciprocal 1 (i p) := by
  have g := inverseRoot_spec (goodSquare 1 (i p)) (good_constant 1 (i p))
  change constantCoeff (goodReciprocal 1 (i p))=1 ∧ _ at g
  let B := map i H.density
  have c : constantCoeff B=1 := by dsimp only [B]; rw [cc_map,H.center,map_one]
  have e := congrArg (map i) H.square
  simp only [quintic,map_mul,map_pow,map_add,map_one,map_ofNat,map_C,map_X] at e
  change B^2*goodSquare 1 (i p)=1 at e
  have nz : goodSquare 1 (i p)≠0 := by intro bad; rw [bad,mul_zero] at e; exact zero_ne_one e
  rcases eq_or_eq_neg_of_sq_eq_sq B (goodReciprocal 1 (i p)) (mul_right_cancel₀ nz (e.trans g.2.symm)) with h|h
  · exact h
  · have bad := congrArg constantCoeff h
    rw [c,map_neg,g.1] at bad
    norm_num at bad

/-- Adding any signed nonzero infinity parameter preserves the two finite
primitive sums with the stipulated contribution from infinity. This constructs
the next pair and proves the identities simultaneously for all coefficient maps. -/
theorem integrated_addition [IsDomain O] [CharZero O] {p : O} (F : Frame p) (H : InfinityBranch p)
    (P : Pair (C p)) (cent : Centered F P) (s : O⟦X⟧) (hz : constantCoeff s=0) (nz : s≠0) :
    ∃ (Q : Pair (C p)) (S : O⟦X⟧), SameCenter P Q ∧ Centered F Q ∧ constantCoeff S=1 ∧
      S^2=quintic 1 (C p) 1 (s^2) ∧ S*H.density.subst s=1 ∧ Nonempty (Step P Q s S) ∧
      ∀ i : O →+* K, diskSum F i Q 0=diskSum F i P 0-arc i (X^2*H.density) s ∧
        diskSum F i Q 1=diskSum F i P 1-arc i H.density s := by
  obtain ⟨S,ss,on,inv⟩ := H.at_parameter s hz
  obtain ⟨Q,next,⟨T⟩⟩ := move P s S hz ss on
  have qc := cent.next next
  have pu := (cent.y₁ ▸ branch_unit F.first : IsUnit (2*constantCoeff P.y₁))
  have pv := (cent.y₂ ▸ branch_unit F.second : IsUnit (2*constantCoeff P.y₂))
  obtain ⟨U⟩ := speeds_exist P pu pv
  obtain ⟨V⟩ := speeds_exist Q (qc.y₁ ▸ branch_unit F.first) (qc.y₂ ▸ branch_unit F.second)
  obtain ⟨h₀,h₁⟩ := integral_transport T next hz ss on nz pu pv inv U V
  refine ⟨Q,S,next,qc,ss,on,inv,⟨T⟩,fun i => ?_⟩
  have h := HasSubst.of_constantCoeff_zero' hz
  constructor <;> apply PowerSeries.derivative.ext
  · rw [map_sub,diskSum_derivative i qc V,diskSum_derivative i cent U,arc_derivative _ _ _ hz]
    simp only [pow_zero,one_mul,subst_mul h,subst_pow h,subst_X h,←map_sub]
    apply congrArg (map i)
    linear_combination h₀
  · rw [map_sub,diskSum_zero i qc,diskSum_zero i cent,arc_zero _ _ _ hz,sub_zero]
  · rw [map_sub,diskSum_derivative i qc V,diskSum_derivative i cent U,arc_derivative _ _ _ hz]
    simp only [pow_one,←map_sub]
    apply congrArg (map i)
    linear_combination h₁
  · rw [map_sub,diskSum_zero i qc,diskSum_zero i cent,arc_zero _ _ _ hz,sub_zero]

end
end Proofs.Beal.SeventeenIntegratedAddition
