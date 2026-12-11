module

public import Proofs.Beal.SeventeenOcticJacobian

/-! # Evaluating the ramified descent character on every reduced divisor -/

@[expose] public section
namespace Proofs.Beal.SeventeenReducedCharacter

open Polynomial ElevenAffineRing ElevenMumfordReduce SeventeenCurveDescent
open SeventeenCurveLocalization SeventeenRotationKernel SeventeenKummerEvaluation
open scoped nonZeroDivisors
noncomputable section
variable {k : Type*} [Field k] {d : k}
local notation "ι" => algebraMap k[X] (Curve d)

private theorem graph_mul (p q v : k[X]) (cv : p*q∣branchPolynomial (-d)-v^2)
    (cop : IsCoprime p q ∨ IsCoprime p v) (two : (2:k)≠0) :
    mumfordIdeal (-d) p v*mumfordIdeal (-d) q v=mumfordIdeal (-d) (p*q) v := by
  let I := mumfordIdeal (-d) p v
  let J := mumfordIdeal (-d) q v
  let H := mumfordIdeal (-d) (p*q) v
  let D := ElevenAffineRing.ordinate (-d)-ι v
  have pI : ι p∈I := Ideal.subset_span (Set.mem_insert _ _)
  have qJ : ι q∈J := Ideal.subset_span (Set.mem_insert _ _)
  have dI : D∈I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have dJ : D∈J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have dH : D∈H := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have pqH : ι (p*q)∈H := Ideal.subset_span (Set.mem_insert _ _)
  have pq : ι (p*q)∈I*J := by rw [map_mul]; exact Ideal.mul_mem_mul pI qJ
  apply le_antisymm
  · rw [mumfordIdeal,mumfordIdeal,Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro w (rfl|rfl|rfl|rfl)
    · exact map_mul ι p q ▸ pqH
    · exact H.mul_mem_left _ dH
    · exact H.mul_mem_right _ dH
    · exact H.mul_mem_left _ dH
  · apply Ideal.span_le.mpr
    rintro w (rfl|rfl)
    · exact pq
    have pd : ι p*D∈I*J := Ideal.mul_mem_mul pI dJ
    have scale {r s : k[X]} (one : r*p+s*q=1) : D=ι r*(ι p*D)+ι s*(D*ι q) := by
      have eq : ι r*ι p+ι s*ι q=1 := by simpa only [map_add,map_mul,map_one] using congrArg ι one
      linear_combination -D*eq
    rcases cop with ⟨r,s,one⟩|⟨r,s,one⟩
    · rw [show ElevenAffineRing.ordinate (-d)-ι v=D from rfl,scale one]
      exact (I*J).add_mem ((I*J).mul_mem_left _ pd) ((I*J).mul_mem_left _ (Ideal.mul_mem_mul dI qJ))
    · obtain ⟨w,hw⟩ := cv
      have eq : D*(ElevenAffineRing.ordinate (-d)+ι v)=ι (p*q)*ι w := by
        rw [show D=ElevenAffineRing.ordinate (-d)-ι v from rfl,ordinate_sub_mul_add,hw,map_mul]
      have vd : ι (C (2:k))*(ι v*D)∈I*J := by
        have e : ι (C (2:k))*(ι v*D)=ι (p*q)*ι w-D*D := by
          simp only [map_ofNat]
          dsimp [D] at eq ⊢
          linear_combination eq
        rw [e]
        exact (I*J).sub_mem ((I*J).mul_mem_right _ pq) (Ideal.mul_mem_mul dI dJ)
      have hv : ι v*D∈I*J := by
        have e : ι (C (2:k)⁻¹)*ι (C (2:k))=1 := by rw [←map_mul,←map_mul,inv_mul_cancel₀ two,map_one,map_one]
        have m := (I*J).mul_mem_left (ι (C (2:k)⁻¹)) vd
        rwa [←mul_assoc,e,one_mul] at m
      have e : ι r*ι p+ι s*ι v=1 := by simpa only [map_add,map_mul,map_one] using congrArg ι one
      have m := (I*J).add_mem ((I*J).mul_mem_left (ι r) pd) ((I*J).mul_mem_left (ι s) hv)
      change D∈I*J
      convert m using 1
      linear_combination -D*e

def graph (d : k) (u v : k[X]) : Ideal (Cover d) := (mumfordIdeal (-d) u v).map (fromCurve d)

theorem graph_span (u v : k[X]) :
    graph d u v=Ideal.span {atX d u,y d-atX d v} := by
  simp only [graph,mumfordIdeal,Ideal.map_span,Set.image_pair,map_sub,fromCurve_y,fromCurve_poly]

theorem graph_map {l : Type*} [Field l] (i : k →+* l) {e : l} (h : i d=e) (u v : k[X]) :
    (graph d u v).map (coverMap i h)=graph e (u.map i) (v.map i) := by
  rw [graph_span,Ideal.map_span,Set.image_pair,graph_span,map_sub,
    SeventeenOcticJacobian.map_atX,SeventeenOcticJacobian.map_atX]
  change Ideal.span {_,coverMap i h (algebraMap k[X] _ X)-_}=_
  rw [map_base,map_X]
  rfl

theorem graph_linear (a : k) (v : k[X]) (cv : a^5=(v.eval a)^2-d) :
    graph d (X-C a) v=pointIdeal a (v.eval a) cv := by
  have cong := mumfordIdeal_congr (c:= -d) (v':=C (v.eval a)) (X_sub_C_dvd_sub_C_eval (p:=v) (a:=a))
  rw [graph,cong,←graph,graph_span,point_generators,map_sub]
  rw [show atX d X=x d from eval₂_X ..,show atX d (C a)=constMap d a from eval₂_C ..,
    show atX d (C (v.eval a))=constMap d (v.eval a) from eval₂_C ..]

def rootPoly (s : Multiset k) : k[X] := (s.map fun r => X-C r).prod
def ordinatePoly (s : Multiset k) (v : k[X]) : k[X] := (s.map fun r => X-C (v.eval r)).prod

private theorem graph_coprime (a : k) (q v : k[X]) (sm : Squarefree (branchPolynomial (-d)))
    (cv : (X-C a)*q∣branchPolynomial (-d)-v^2) : IsCoprime (X-C a) q ∨ IsCoprime (X-C a) v := by
  let P := X-C a
  have irr : Irreducible P := irreducible_X_sub_C a
  by_contra! both
  have pq : P∣q := (irr.isCoprime_or_dvd q).resolve_left both.1
  have pv : P∣v := (irr.isCoprime_or_dvd v).resolve_left both.2
  have sq : P*P∣branchPolynomial (-d) := by
    have e := dvd_add ((mul_dvd_mul_left P pq).trans cv) (show P*P∣v^2 by rw [sq]; exact mul_dvd_mul pv pv)
    rwa [sub_add_cancel] at e
  exact irr.not_isUnit (sm P sq)

local instance coverFree (a : k) : Module.Free k[X] (Cover a) := Module.Free.of_basis (basis a).basis
local instance coverFinite (a : k) : Module.Finite k[X] (Cover a) := (basis a).finite

variable [IsDedekindDomain (Cover d)]

/-- The norm on the ordinate line counts each abscissa with its multiplicity,
including collisions of ordinates and tangent divisors. -/
theorem split_norm [CharZero k] (dn : d≠0) (s : Multiset k) (v : k[X])
    (cv : rootPoly s ∣ branchPolynomial (-d)-v^2) :
    Ideal.relNorm k[X] (graph d (rootPoly s) v)=Ideal.span {ordinatePoly s v} := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPoly,ordinatePoly,graph_span,Ideal.span_insert]
  | cons a s ih =>
    have c := cv
    simp only [rootPoly,Multiset.map_cons,Multiset.prod_cons] at c
    change (X-C a)*rootPoly s∣_ at c
    have first := (dvd_mul_right (X-C a) (rootPoly s)).trans c
    have tail := (dvd_mul_left (rootPoly s) (X-C a)).trans c
    have ev := eval_eq_zero_of_dvd_of_eval_eq_zero first (show Polynomial.eval a (X-C a)=0 from by simp)
    simp only [branchPolynomial,eval_sub,eval_pow,eval_X,eval_C] at ev
    have eq : a^5=(v.eval a)^2-d := by linear_combination ev
    have fact := graph_mul (X-C a) (rootPoly s) v c
      (graph_coprime a _ _ (branchPolynomial_squarefree (neg_ne_zero.mpr dn)) c) two_ne_zero
    have fact' := congrArg (Ideal.map (fromCurve d)) fact
    rw [Ideal.map_mul] at fact'
    change graph d (X-C a) v*graph d (rootPoly s) v=graph d ((X-C a)*rootPoly s) v at fact'
    rw [show rootPoly (a ::ₘ s)=(X-C a)*rootPoly s by simp [rootPoly]]
    rw [←fact',map_mul,graph_linear a v eq,pointNorm,ih tail,Ideal.span_singleton_mul_span_singleton]
    simp [ordinatePoly]

theorem ordinate_eval (s : Multiset k) (v : k[X]) (b : k) :
    (ordinatePoly s v).eval b=(-1:k)^s.card*(s.map fun a => v.eval a-b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [ordinatePoly]
  | cons r s ih =>
    rw [show ordinatePoly (r ::ₘ s) v=(X-C (v.eval r))*ordinatePoly s v by simp [ordinatePoly]]
    simp only [eval_mul,eval_sub,eval_X,eval_C,ih,Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ]
    ring

omit [IsDedekindDomain (Cover d)] in
theorem graph_ne_zero (u v : k[X]) : graph d u v≠⊥ :=
  (Ideal.map_eq_bot_iff_of_injective (curveEquiv d).symm.injective).not.mpr (mumfordIdeal_ne_bot u v)

def graphIdeal (d : k) [IsDedekindDomain (Cover d)] (u v : k[X]) : (Ideal (Cover d))⁰ :=
  ⟨graph d u v,mem_nonZeroDivisors_of_ne_zero (graph_ne_zero u v)⟩

variable {T : Type*} [Field T] [CharZero T] [Algebra k T]

/-- The generator of the ordinate norm evaluates to the Mumford resultant at
every ordinate, up to a single nonzero scalar independent of the ordinate. -/
theorem norm_evaluation (dn : d≠0) (u v : k[X]) (mon : u.Monic)
    (cv : u∣branchPolynomial (-d)-v^2) :
    ∃ c : AlgebraicClosure T, c≠0 ∧ ∀ z : T,
      algebraMap T (AlgebraicClosure T) (evalRoot z (normGenerator (graphIdeal d u v):k[X]))=
      c*algebraMap T (AlgebraicClosure T) (value (u.map (algebraMap k T)) (v.map (algebraMap k T)) z) := by
  let M := AlgebraicClosure T
  let j := algebraMap T M
  let i := j.comp (algebraMap k T)
  let U := u.map i
  let V := v.map i
  let p : k[X] := normGenerator (graphIdeal d u v)
  have hm : U.Monic := mon.map i
  have hs : U.Splits := IsAlgClosed.splits U
  have hi : i d≠0 := (map_ne_zero i).mpr dn
  let : IsDedekindDomain (Cover (i d)) := cover_dedekind hi
  have cvi := map_dvd (mapRingHom i) cv
  have mapped : U∣branchPolynomial (-(i d))-V^2 := by
    simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_pow,branchPolynomial,
      Polynomial.map_X,map_C,map_neg,Polynomial.map_neg] using cvi
  have rootEq : rootPoly U.roots=U := (hs.eq_prod_roots_of_monic hm).symm
  have norm := split_norm hi U.roots V (by rw [rootEq]; exact mapped)
  rw [rootEq] at norm
  have equal : Ideal.span {p.map i}=Ideal.span {ordinatePoly U.roots V} := by
    calc
      _=(Ideal.span {p}).map (mapRingHom i) := by rw [Ideal.map_span,Set.image_singleton]; rfl
      _=_ := by
        rw [show Ideal.span {p}=Ideal.relNorm k[X] (graph d u v) from span_generator (graphIdeal d u v),
          ideal_norm_commutes i (rfl : i d=i d),graph_map]; exact norm
  obtain ⟨unit,e⟩ := Ideal.span_singleton_eq_span_singleton.mp equal.symm
  obtain ⟨s,su,sc⟩ := Polynomial.isUnit_iff.mp unit.isUnit
  rw [←sc] at e
  refine ⟨(-1:M)^U.roots.card*s,mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) su.ne_zero,?_⟩
  intro z
  have ep := congrArg (Polynomial.eval (j z)) e
  rw [eval_mul,eval_C,ordinate_eval,←value_on_split U V hm hs] at ep
  have eh : j (evalRoot z p)=(p.map i).eval (j z) := by
    change j (p.eval₂ (algebraMap k T) z)=_
    rw [hom_eval₂,eval_map]
  have vj : j (value (u.map (algebraMap k T)) (v.map (algebraMap k T)) z)=value U V (j z) := by
    rw [value_map,Polynomial.map_map,Polynomial.map_map]
  change j (evalRoot z p)=_*j _
  rw [eh,vj,←ep]
  ring

variable [IsDedekindDomain (Curve d)] [Fact (Irreducible (branchPoly d))]

theorem character_pair (B : T) (hB : B^2=algebraMap k T d) (dn : d≠0)
    (u v : k[X]) (mon : u.Monic) (cv : u∣branchPolynomial (-d)-v^2) (cn : u.coeff 0≠0) :
    ∃ w : Tˣ, (w:T)=value (u.map (algebraMap k T)) (v.map (algebraMap k T)) B ∧
      curveCharacter B hB (pairClass d u v)=QuotientGroup.mk' (fifthPowers T) w := by
  let i := algebraMap k T
  let U := u.map i
  let V := v.map i
  let x := (-1:T)^U.natDegree*U.coeff 0
  have xn : x≠0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by
    change (u.map i).coeff 0≠0; rw [coeff_map,_root_.map_ne_zero]; exact cn)
  have mapped : U∣X^5+C (B^2)-V^2 := by
    rw [hB]
    simpa only [U,V,branchPolynomial,coe_mapRingHom,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,map_C,map_neg,sub_neg_eq_add,Polynomial.map_add] using map_dvd (mapRingHom i) cv
  have product := product_eq_fifth (mon.map i) B mapped
  change value U V B*value U V (-B)=x^5 at product
  have nz := mul_ne_zero_iff.mp (product ▸ pow_ne_zero 5 xn)
  let p := normGenerator (graphIdeal d u v)
  let j := algebraMap T (AlgebraicClosure T)
  obtain ⟨c,nc,ev⟩ := norm_evaluation (T:=T) dn u v mon cv
  have ep (z : T) : j (evalRoot z (p:k[X]))=c*j (value U V z) := ev z
  have free : ¬branchPoly d∣(p:k[X]) := by
    intro hd
    exact (mul_ne_zero nc ((map_ne_zero j).mpr nz.1)) ((ep B).symm.trans
      (by rw [(branch_kernel B hB _).mpr hd,map_zero]))
  let t := signedSymbol B hB p
  have ratio : (t:T)=value U V B/value U V (-B) := by
    rw [show (t:T)=_ from signed_unramified B hB p free]
    apply j.injective
    rw [map_div₀,map_div₀,ep,ep,mul_div_mul_left _ _ nc]
  let w := Units.mk0 (value U V B) nz.1
  let r := Units.mk0 x xn
  have eq : t^3=w*(w/r^3)^5 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_div_eq_div_val,Units.val_mk0,w,r]
    have e : (t:T)=value U V B^2/x^5 := by rw [ratio,←product]; field_simp [nz.1,nz.2]
    rw [e]
    ring
  refine ⟨w,rfl,?_⟩
  have rep : pairClass d u v=ClassGroup.mk0 (graphIdeal d u v) := ClassGroup.mulEquiv_mk0 _ _
  rw [rep,character_mk0]
  change (QuotientGroup.mk' (fifthPowers T) t)^3=_
  rw [←map_pow,eq,map_mul,show QuotientGroup.mk' (fifthPowers T) ((w/r^3)^5)=1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩]
  exact mul_one (QuotientGroup.mk' (fifthPowers T) w)

section Global
open SeventeenOcticJacobian SeventeenConductorSupport SeventeenUnitDetection

private theorem global_nonzero : globalD≠0 := fun e => global_no_square 0 (by simp [e])

private theorem global_fixed (p : globalBase[X]) :
    (p.map globalBase.subtype).map j.toRingHom=p.map globalBase.subtype := by
  rw [Polynomial.map_map]
  have h : j.toRingHom.comp globalBase.subtype=globalBase.subtype :=
    RingHom.ext fun a => a.property
  rw [h]

/-- The explicit global character evaluates to the ordinary resultant for a
reduced representative of every class, with the required fixed coefficients. -/
theorem global_evaluation (P : GlobalGroup) : ∃ (u v : E[X]) (a : Eˣ),
    u.Monic ∧ u.natDegree≤2 ∧ u.map j.toRingHom=u ∧ v.map j.toRingHom=v ∧
    u ∣ X^5+C ((branch .oddRamified)^2)-v^2 ∧
    (a:E)=value u v (branch .oddRamified) ∧
    SeventeenCurveDescent.globalCharacter P.toMul=globalClass a := by
  let : IsDedekindDomain (Curve globalD) :=
    ElevenAffineDedekind.quintic_isDedekindDomain _ (neg_ne_zero.mpr global_nonzero)
  let f := ClassGroup.mulEquiv (curveEquiv globalD).symm
  obtain ⟨u,v,mon,deg,_,cv,rep⟩ := ElevenLocalTorsion.exists_reduced_representative (f.symm P.toMul)
  have pp : P.toMul=pairClass globalD u v := f.symm_apply_eq.mp rep
  have c : u∣branchPolynomial (-globalD)-v^2 := by simpa only [neg_sub] using dvd_neg.mpr cv
  have cur : u∣X^5+C globalD-v^2 := by simpa [branchPolynomial] using c
  have cn := constant_ne_zero global_no_square cur
  obtain ⟨a,val,ev⟩ := character_pair (branch .oddRamified) (d:=globalD) rfl global_nonzero u v mon c cn
  refine ⟨u.map globalBase.subtype,v.map globalBase.subtype,a,mon.map _,?_,global_fixed _,global_fixed _,?_,val,?_⟩
  · simpa only [natDegree_map_eq_of_injective globalBase.subtype_injective] using deg
  · have mapped := map_dvd (mapRingHom globalBase.subtype) cur
    simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,map_C,show globalBase.subtype globalD=branch .oddRamified^2 from rfl] using mapped
  · rw [pp]; exact ev

/-- The global geometric input left by this reduction is the converse to
isogeny descent, for arbitrary classes of the actual fixed field. -/
theorem globalInputOfLift (lift : ∀ P : GlobalGroup,
    SeventeenCurveDescent.globalCharacter P.toMul=1 → ∃ Q : GlobalGroup,Q-globalRotate Q=P) : GlobalInput :=
  ⟨global_evaluation,lift⟩

theorem ramified_odd_excluded {W : Type*} {oct : TopologicalSpace OcticGroup}
    [@CompactSpace OcticGroup oct] [AddCommGroup W] [TopologicalSpace W] [T2Space W]
    (lift : ∀ P : GlobalGroup, SeventeenCurveDescent.globalCharacter P.toMul=1 →
      ∃ Q : GlobalGroup,Q-globalRotate Q=P)
    (logarithm : LogarithmInput W oct) (hs : SeventeenStickelberger.StickelbergerRelation)
    (hr : SeventeenStickelberger.RealNormRelation) {a b c : ℤ}
    (nonzero : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (h17 : (17:ℤ)∣a+b)
    (odd : ¬(2:ℤ)∣a*b) : a^17+b^17≠c^5 :=
  SeventeenOcticJacobian.ramified_odd_excluded (globalInputOfLift lift) logarithm hs hr
    nonzero prim h17 odd

end Global

end
end Proofs.Beal.SeventeenReducedCharacter
