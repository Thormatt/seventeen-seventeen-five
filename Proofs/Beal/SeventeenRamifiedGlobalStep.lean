module

public import Proofs.Beal.SeventeenUnitDetection
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # The global obstruction in the ramified exponent-seventeen branch -/

@[expose] public section
namespace Proofs.Beal.SeventeenRamifiedGlobalStep

open Polynomial SeventeenLocalFifthRoot SeventeenLocalBranchField SeventeenLocalUnitReduction
open SeventeenConductorSupport SeventeenConductorUnits SeventeenUnitDescent SeventeenUnitDetection
open SeventeenLocalCurveCharacter
noncomputable section

local instance : IsCyclotomicExtension {5} H L := CyclotomicField.isCyclotomicExtension 5 H
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The local action fixing the conductor-17 field and inverting the fifth root. -/
def conjugate : L →ₐ[H] L :=
  (xi_primitive.powerBasis H).lift xi⁻¹ (by
    rw [IsPrimitiveRoot.powerBasis_gen,←xi_primitive.minpoly_eq_cyclotomic_of_irreducible
      cyclotomic_irreducible,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact xi_primitive.inv.isRoot_cyclotomic (by decide))

theorem conjugate_xi : conjugate xi=xi⁻¹ := by
  conv_lhs => rw [←xi_primitive.powerBasis_gen H]
  exact PowerBasis.lift_gen ..

theorem conjugate_involutive : Function.Involutive conjugate := by
  have eq : conjugate.comp conjugate=AlgHom.id H L := by
    apply (xi_primitive.powerBasis H).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change conjugate (conjugate xi)=xi
    rw [conjugate_xi,map_inv₀,conjugate_xi,inv_inv]
  exact fun x => DFunLike.congr_fun eq x

/-- The global choice of sign specializes to the branch used by the disk character. -/
theorem embedding_ramified_branch : embedding (branch .oddRamified)=toField B := by
  have h := congrArg toField branch_identity
  simp only [map_mul,map_sub,map_one,map_pow,map_add,map_ofNat] at h
  change (1-localZ)*toField B=16*17^4*(1+localZ) at h
  have nonzero : 1-localZ≠0 := sub_ne_zero.mpr (Ne.symm (localZ_primitive.ne_one (by decide)))
  simp only [branch,SeventeenConductorSupport.ratio,map_mul,map_pow,map_ofNat,map_div₀,map_add,
    map_sub,map_one,embedding_z]
  field_simp [nonzero]
  linear_combination -h

theorem conjugate_embedding (x : E) : conjugate (embedding x)=embedding (h x) := by
  let f := (conjugate.toRingHom.comp embedding.toRingHom).toRatAlgHom
  let g := embedding.comp h.toAlgHom
  suffices f=g from DFunLike.congr_fun this x
  apply (primitive85.powerBasis ℚ).algHom_ext
  rw [IsPrimitiveRoot.powerBasis_gen]
  change conjugate (embedding ζ)=embedding (h ζ)
  have gen : ζ=z^7*ξ^3 := by
    change ζ=(ζ^5)^7*(ζ^17)^3
    rw [←pow_mul,←pow_mul,←pow_add,show 5*7+17*3=85+1 by decide,pow_succ,primitive85.pow_eq_one,one_mul]
  have base : conjugate localZ=localZ := conjugate.commutes _
  rw [gen,map_mul,map_pow,map_pow,embedding_z,embedding_xi,map_mul,map_pow,map_pow,
    base,conjugate_xi,map_mul,map_pow,map_pow,h_z,h_xi,map_mul,map_pow,map_pow,map_inv₀,
    embedding_z,embedding_xi]

abbrev powers := SeventeenLocalDivisionPoint.fifthPowers
abbrev LocalClasses := SeventeenLocalDivisionPoint.Classes
abbrev conjUnits := Units.map conjugate.toRingHom.toMonoidHom

def conjugateQuotient :=
  QuotientGroup.map powers powers conjUnits (by
    rintro x ⟨w,rfl⟩
    exact ⟨conjUnits w,(map_pow conjUnits w 5).symm⟩)

def conjugateClass : LocalClasses →+ LocalClasses := conjugateQuotient.toAdditive

theorem conjugate_ordinary (T : SeventeenFiveCompletion.R) :
    conjugateClass (ordinaryClass T)=ordinaryClass T := by
  have fixed : conjugate (evaluation T)=evaluation T := by
    by_cases ht : T=0
    · rw [ht,evaluation_at_center,map_one]
    · rw [evaluation_off_center ht,yCoord,map_sub,map_div₀,map_pow]
      have disk (r : SeventeenFiveCompletion.R) : conjugate (diskMap r)=diskMap r := conjugate.commutes _
      rw [disk,disk,show conjugate (toField B)=toField B from conjugate.commutes _]
  apply congrArg (fun u : Lˣ => unitClass u)
  exact Units.ext fixed

/-- Localizing a negative global unit gives an anti-invariant class. -/
theorem conjugate_restricted (c : Additive unitClasses) :
    conjugateClass (restrictClasses c) = -restrictClasses c := by
  obtain ⟨u,hu,he⟩ := c.toMul.property
  change globalClass (toGlobalUnit u)=c.toMul.val at he
  apply Additive.toMul.injective
  change _ = (localization c.toMul.val)⁻¹
  change conjugateQuotient (localization c.toMul.val) = _
  rw [←he]
  let t := toLocalUnit (toGlobalUnit u)
  change (QuotientGroup.mk' powers) (conjUnits t) = ((QuotientGroup.mk' powers) t)⁻¹
  apply (mul_eq_one_iff_eq_inv).mp
  rw [←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨b,hb⟩ := negative_norm_fifth hu
  have norm : conjugate (t:L)*(t:L)=embedding b^5 := by
    change conjugate (embedding ((u:O):E))*embedding ((u:O):E)=_
    rw [conjugate_embedding,mul_comm,←map_mul,←map_pow]
    exact congrArg embedding hb
  have nz : embedding b≠0 := by
    intro eq
    rw [eq,zero_pow (by decide : 5≠0)] at norm
    exact (mul_ne_zero (Units.ne_zero (conjUnits t)) (Units.ne_zero t)) norm
  exact ⟨Units.mk0 _ nz,Units.ext norm.symm⟩


/-- On the disk this character agrees with ordinary evaluation. It vanishes on
all global descent classes, without any hypothesis on other base-local divisors. -/
def traceClass : LocalClasses →+ LocalClasses where
  toFun v := (3:ℕ) • (v+conjugateClass v)
  map_zero' := by rw [map_zero,_root_.zero_add]; exact nsmul_zero (M:=LocalClasses) 3
  map_add' x y := by rw [map_add]; abel

theorem trace_ordinary (t : SeventeenFiveCompletion.R) :
    traceClass (ordinaryClass t)=ordinaryClass t := by
  change (3:ℕ) • (ordinaryClass t+conjugateClass (ordinaryClass t))=_
  rw [conjugate_ordinary]
  calc
    _ = (5:ℕ) • ordinaryClass t+ordinaryClass t := by abel
    _ = _ := by rw [SeventeenLocalDivisionPoint.exponent]; exact _root_.zero_add (ordinaryClass t)

theorem trace_restricted (c : Additive unitClasses) : traceClass (restrictClasses c)=0 := by
  change (3:ℕ) • (restrictClasses c+conjugateClass (restrictClasses c))=0
  rw [conjugate_restricted,_root_.add_neg_cancel (restrictClasses c)]; exact nsmul_zero (M:=LocalClasses) 3

variable {G J : Type*} [AddCommGroup G] [AddCommGroup J]

/-- Geometric inputs over the global and local fields containing the rotation.
The resultant is taken on the twist actually associated to the ramified branch. -/
structure DescentGeometry (G J : Type*) [AddCommGroup G] [AddCommGroup J] where
  loc : G →+ J
  rotation : MumfordRotation J
  globalRotate : G →+ G
  rotate_commutes (p) : loc (globalRotate p)=rotation.rotate (loc p)
  globalEval : G →+ Additive GlobalClasses
  localEval : J →+ LocalClasses
  reduced (p) : ∃ (u v : E[X]) (a : Eˣ),
    u.Monic ∧ u.natDegree≤2 ∧ u.map j.toRingHom=u ∧ v.map j.toRingHom=v ∧
    u ∣ X^5+C ((branch .oddRamified)^2)-v^2 ∧
    (a:E)=SeventeenKummerEvaluation.value u v (branch .oddRamified) ∧
    globalEval p=Additive.ofMul (globalClass a)
  eval_commutes (p) : localEval (loc p)=Additive.ofMul (localization (globalEval p).toMul)
  local_kernel (q) : localEval (q-rotation.rotate q)=0
  global_exact (p) : globalEval p=0 → ∃ r, r-globalRotate r=p

variable (A : DescentGeometry G J)
  (hS : SeventeenStickelberger.StickelbergerRelation)
  (hR : SeventeenStickelberger.RealNormRelation)

include hS hR in
theorem global_mem (p : G) : (A.globalEval p).toMul∈unitClasses := by
  obtain ⟨u,v,a,mon,deg,ju,jv,curve,ha,ev⟩ := A.reduced p
  rw [ev]
  exact descent_class_mem hS hR _ mon deg ju jv curve ha

def globalCharacter : G →+ Additive unitClasses where
  toFun p := Additive.ofMul ⟨(A.globalEval p).toMul,global_mem A hS hR p⟩
  map_zero' := by apply Additive.toMul.injective; apply Subtype.ext; exact congrArg Additive.toMul A.globalEval.map_zero
  map_add' x y := by apply Additive.toMul.injective; apply Subtype.ext; exact congrArg Additive.toMul (A.globalEval.map_add x y)

def square : SeventeenDivision.DescentSquare G J (Additive unitClasses) LocalClasses where
  loc := A.loc
  globalStep := AddMonoidHom.id _ - A.globalRotate
  localStep := AddMonoidHom.id _ - A.rotation.rotate
  globalClass := globalCharacter A hS hR
  localClass := A.localEval
  restrict := restrictClasses
  step_commutes p := by change A.loc (p-_) = _; rw [map_sub,A.rotate_commutes]; rfl
  class_commutes p := (A.eval_commutes p).symm
  detect := restrictClasses_injective
  unique_local := rotation_injective A.rotation
  local_kernel := A.local_kernel
  global_lift p h := A.global_exact p (congrArg (fun t : Additive unitClasses =>
    Additive.ofMul t.toMul.val) h)

include hS hR in
/-- The fourth iterate of 1−ρ and restriction injectivity force the trace
character of the particular local division point to vanish. -/
theorem trace_zero_of_global_multiple (m : ℕ) (q : J)
    (global : (5^m:ℕ) • q ∈ Set.range A.loc) : traceClass (A.localEval q)=0 := by
  let r := A.rotation.rotate
  let t := -r+r.comp r-r.comp (r.comp r)
  let D := square A hS hR
  have stable (x : J) (hx : x∈Set.range D.loc) : t x∈Set.range D.loc := by
    obtain ⟨p,rfl⟩ := hx
    use -A.globalRotate p+A.globalRotate (A.globalRotate p)-A.globalRotate (A.globalRotate (A.globalRotate p))
    change A.loc _= -r (A.loc p)+r (r (A.loc p))-r (r (r (A.loc p)))
    simp only [map_sub,map_add,map_neg,A.rotate_commutes,r]
  have four (x : J) : t (5 • x)=D.localStep^[4] x := by
    change -(r (5 • x))+r (r (5 • x))-r (r (r (5 • x)))=_
    let f (y : J) := y-r y
    change _=f (f (f (f x)))
    simp only [f,map_sub,map_nsmul,r]
    linear_combination (norm := abel) -A.rotation.orbitSum x
  obtain ⟨p,hp⟩ := SeventeenDivision.lift_five_power D t stable four m q global
  rw [←hp]
  change traceClass (D.localClass (D.loc p))=0
  rw [←D.class_commutes]
  exact trace_restricted _

open SeventeenOcticPrimitives SeventeenDiskPrimitives SeventeenFiveCompletion SeventeenRamifiedParameter
open scoped PowerSeries

variable {K W : Type*} [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
  [AddCommGroup W] [TopologicalSpace W] [T2Space W]

/-- Required identifications on the octic disk, stated independently of any
putative integer solution. Rationality is only required at explicit coordinates. -/
structure DiskGeometry (A : DescentGeometry G J) (K W : Type*) [AddCommGroup K]
    [TopologicalSpace K] [AddCommGroup W] [TopologicalSpace W] where
  inclusion : K →+ J
  faithful : Function.Injective inclusion
  point : R → K
  logarithm : K →+ W
  chart : R × R →+ W
  cont_log : Continuous logarithm
  cont_chart : Continuous chart
  torsion_kernel (P) : logarithm P=0 → IsOfFinAddOrder P
  coords (S F : R⟦X⟧) (D : IntegratedDifferential F 2) (I : IntegratedDifferential F 0) :
    PowerSeries.constantCoeff S=1 → S*F=1 →
    S^2=(1+PowerSeries.C origin*PowerSeries.X^2)^5+PowerSeries.C (curveConstant five)*PowerSeries.X^10 →
    ∀ t, logarithm (point t)=chart (D.value 0 t,I.value 0 t)
  eval_disk (t) : A.localEval (inclusion (point t))=ordinaryClass t
  rational_point (t : R) (w : Integers) (u d : ℤ) (hu : u≠0) :
    xCoord t=4*diskMap (ι five w)/(u:L)^2 → yCoord t=16*(d:L)/(u:L)^5 →
    inclusion (point t)∈Set.range A.loc

include hS hR in
/-- Conditional exclusion with the concrete global-unit and local-sample
computations. No Jacobian, logarithm, or isogeny exactness is supplied here. -/
theorem ramified_odd_excluded (B : DiskGeometry A K W) {a b c : ℤ}
    (nonzero : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1)
    (h17 : (17:ℤ) ∣ a+b) (odd : ¬(2:ℤ) ∣ a*b) : a^17+b^17≠c^5 := by
  intro eqn
  obtain ⟨S,F,D,I,u,n,m,w,p,h0,hinv,hsq,_,hu,_,hn,hx,hy,division⟩ :=
    ordinary_division (J:=K) (W:=W) nonzero prim eqn h17 odd
  let T : R := (u:R)*(p.unit:R)
  let char := traceClass.comp (A.localEval.comp B.inclusion)
  have disk (t : R) : char (B.point t)=ordinaryClass t := by
    change traceClass (A.localEval (B.inclusion (B.point t)))=_
    rw [B.eval_disk,trace_ordinary]
  obtain ⟨q,hq,hc⟩ := division B.point B.logarithm B.chart char B.cont_log B.cont_chart
    (five_injective_on_base A.rotation B.inclusion B.faithful) B.torsion_kernel
    (B.coords S F D I h0 hinv hsq) disk
  have une : u≠0 := hu ▸ mul_ne_zero (pow_ne_zero _ (by decide)) (fun e => hn (e ▸ dvd_zero _))
  apply hc
  apply trace_zero_of_global_multiple A hS hR m
  rw [←map_nsmul,hq]
  exact B.rational_point T w u (a-b) une hx (by simpa only [Int.cast_sub] using hy)

end
end Proofs.Beal.SeventeenRamifiedGlobalStep
