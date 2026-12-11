module

public import Proofs.Beal.SeventeenLocalUnitReduction
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Detecting the conductor-85 unit subgroup at five -/

@[expose] public section
namespace Proofs.Beal.SeventeenUnitDetection

open scoped Matrix
open Polynomial SeventeenConductorUnits SeventeenConductorSupport SeventeenLocalUnitReduction
private abbrev F := ZMod 5
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Coeffs := List F

/-- Low-degree coefficient first. -/
private noncomputable def poly : Coeffs → F[X]
  | [] => 0
  | a::v => C a+X*poly v

private def sub : Coeffs → Coeffs → Coeffs
  | [], b => b.map Neg.neg
  | a::v, [] => a::v
  | a::v, b::w => (a-b)::sub v w

private def shift (n : ℕ) (a : Coeffs) := List.replicate n 0 ++ a
private def diff (n : ℕ) (a : Coeffs) := sub a (shift n a)
private def cubeDiff (n : ℕ) (a : Coeffs) := diff n (diff n (diff n a))

private theorem poly_neg (v : Coeffs) : poly (v.map Neg.neg)= -poly v := by
  induction v with
  | nil => simp [poly]
  | cons a v ih => simp [poly,ih]; ring

private theorem poly_sub (v w : Coeffs) : poly (sub v w)=poly v-poly w := by
  induction v generalizing w with
  | nil => simp [sub,poly_neg,poly]
  | cons a v ih =>
    cases w with
    | nil => simp [sub,poly]
    | cons b w => simp only [sub,poly,map_sub,ih]; ring

private theorem poly_shift (n : ℕ) (v : Coeffs) : poly (shift n v)=X^n*poly v := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change poly (List.replicate (n+1) 0 ++ v)=_
    rw [List.replicate_succ,List.cons_append,poly,map_zero,zero_add]
    rw [←shift,ih,pow_succ]
    ring

private theorem poly_diff (n : ℕ) (v : Coeffs) : poly (diff n v)=(1-X^n)*poly v := by
  rw [diff,poly_sub,poly_shift]; ring

private theorem poly_cubeDiff (n : ℕ) (v : Coeffs) :
    poly (cubeDiff n v)=(1-X^n)^3*poly v := by
  simp only [cubeDiff,poly_diff]; ring

private theorem poly_zero {v : Coeffs} (h : v.all (· == 0)=true) : poly v=0 := by
  induction v with
  | nil => rfl
  | cons a l ih =>
    simp at h
    simp [poly,h.1,ih (by simpa using h.2)]

private def digits : ℕ → ℕ → Coeffs
  | 0, _ => []
  | n+1, a => ((a%5:ℕ):F)::digits n (a/5)

private def digit (a n : ℕ) : F := ((a/5^n)%5:ℕ)

private theorem coeff_digits (a n k : ℕ) : (poly (digits n a)).coeff k =
    if k<n then digit a k else 0 := by
  induction n generalizing a k with
  | zero => simp [digits,poly]
  | succ n ih =>
    cases k with
    | zero => simp [digits,poly,digit]
    | succ k =>
      simp only [digits,poly,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,
        Nat.succ_lt_succ_iff,ih]
      simp [digit,Nat.div_div_eq_div_mul,pow_succ']

private noncomputable abbrev P := cyclotomic 17 F
private noncomputable abbrev M := P^3

private theorem geometric : (1-X^17 : F[X])=(1-X)*P := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [P,cyclotomic_prime]
  linear_combination (norm := ring) (geom_sum_mul (X:F[X]) 17)

private def columns (i : Fin 16) : ℕ :=
  #[1715432022880141731870799224497172,
    2320305859995260245284259678587004,
    1007019921751137097873997943531764,
    135209926521077502647418270219630,
    1506953678638625105463835292370308,
    2258961035725607722116024658813693,
    1051939869649857628456139460721180,
    1059918069014136635113070237946089,
    289326291503162338774198993728702,
    1410537063533810086530096866850628,
    1154794636037049385913604929787519,
    38879600470182289421087650315510,
    597032760442923133508400324699653,
    2599473066057541567347848173918277,
    255877265591472780830390969250785,
    2695895122099044577583072546932369][i.val]!

private def quotients (i : Fin 16) : ℕ :=
  #[66383432301449278262013852066262418630540451510395236680718402258932647269809749267,
    104894185855587893123760735207196377268956501711521986733824458103674249520674682194,
    57196279507951975058059754500609800000590726293114851586123386006465688088198397654,
    5108276022686314816986257274032641151827788959122368706405649925335588731331652555,
    90273420948088493657443570518518215938721938052768936051997385227158684883135644588,
    100552127457376689944328840345842038302423742960568799141733080877928696284882008073,
    60185310760326183371246605770832677770668106575713274253344192402437314643859863355,
    59145269148494765488730646522839114047356118629150309262110884087167363017883575854,
    10009273033706514395650856502351117507249632617643904126771476083144635689730976309475660122456830663211122,
    21429833147000526348428555010543914535925925563455701227503319406702048419958706649424553388080270859857233,
    20557241601549993723222376520386338684658299568956773472293017136187796776224266502901153792147443763210709,
    1234017545868994418885166500624598589522308102382226329855409299519777187534842234338277865199805862156360,
    17514212932320074656287420663616424681947187672037058853913963390328342950573926364333594515971870431738258,
    67288468839878693086102202069846436186007615466364169808805436144968153414873133189090040985761158523168322,
    4379057700900258976438413616946384157313226852398092046877046208848407449210071646491996943912200927734260,
    69879937109428815022182211245575344395895457766867228695599530884330707115658901353279100835986212317172684][i.val]!

private def pivots (i : Fin 16) : ℕ :=
  #[0,
    1,
    2,
    3,
    4,
    6,
    5,
    7,
    8,
    9,
    12,
    11,
    10,
    39,
    19,
    16][i.val]!

private def inverse (i : Fin 16) : ℕ :=
  #[92645647572,
    110314820331,
    51457340277,
    96421467371,
    4224944476,
    47313760677,
    109998233759,
    91987279076,
    122781657611,
    25336218315,
    87453267704,
    97363028087,
    127871386325,
    72888346954,
    55433977543,
    122322807029][i.val]!

private def cvec (i : Fin 16) := digits 48 (columns i)
private def qvec (i : Fin 16) := digits 160 (quotients i)

private def numerator (a b : ℕ) : Coeffs :=
  sub (diff a (shift (b-1) [(b:F)])) (diff b (shift (a-1) [(a:F)]))

private def check (i : Fin 16) : Bool :=
  let a := posExp i
  let b := negExp i
  (sub (cubeDiff 1 (sub (diff a (diff b (cvec i))) (numerator a b)))
    (cubeDiff 17 (qvec i))).all (· == 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem certificates : ∀ i : Fin 16, check i=true := by decide +kernel

private noncomputable def topPoly (a b : ℕ) : F[X] :=
  (1-X^a)*(X^(b-1)*C (b:F)) - (1-X^b)*(X^(a-1)*C (a:F))

private theorem column_identity (i : Fin 16) :
    (1-X^(posExp i))*(1-X^(negExp i))*poly (cvec i)-topPoly (posExp i) (negExp i)
      = M*poly (qvec i) := by
  have h := poly_zero (certificates i)
  simp only [poly_sub,poly_cubeDiff,poly_diff,numerator,poly_shift,poly,
    mul_zero,add_zero,pow_one,geometric,mul_pow] at h
  apply mul_left_cancel₀ (a:=(1-X:F[X])^3)
    (pow_ne_zero _ (by exact sub_ne_zero.mpr (by simpa using (X_ne_C (1:F)).symm)))
  unfold topPoly
  linear_combination h

noncomputable section

private abbrev S := AdjoinRoot M
private abbrev t : S := AdjoinRoot.root M
private abbrev D := TrivSqZeroExt S S
private def T : D := (t,1)
private abbrev fstMap := TrivSqZeroExt.fstHom F S S

private theorem five_s : (5:S)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap F S) (show (5:F)=0 by decide)

private theorem five_d : (5:D)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap F D) (show (5:F)=0 by decide)

private theorem mod_zero : aeval t M=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

private theorem dual_root : (cyclotomic 85 D).eval T=0 := by
  have h : (aeval T P).fst^3=0 := by
    change (fstMap (aeval T P))^3=0
    rw [←aeval_algHom_apply]
    exact (map_pow (aeval t) P 3).symm.trans mod_zero
  rw [←map_cyclotomic 85 (algebraMap F D),eval_map,←aeval_def,
    cyclotomic_mul_prime_eq_pow_of_not_dvd F (by decide : ¬5 ∣ 17),map_pow]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_pow,pow_succ,h,zero_mul,TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_pow,TrivSqZeroExt.snd_zero]
    change 4 • ((aeval T P).fst^3*(aeval T P).snd)=0
    rw [h,zero_mul,nsmul_zero]

private def specialize : O →ₐ[ℤ] D :=
  primitive85.integralPowerBasis.lift T (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (FaithfulSMul.algebraMap_injective O E)]
    change aeval T (minpoly ℤ ζ)=0
    rw [←show cyclotomic 85 ℤ=minpoly ℤ ζ from cyclotomic_eq_minpoly primitive85 (by decide),
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact dual_root)

private theorem spec_gen : specialize gen=T := by
  rw [gen,←primitive85.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

private def residueUnit : U →* Sˣ :=
  Units.map (fstMap.toRingHom.comp specialize.toRingHom).toMonoidHom
private def tangent (u : U) : S := (specialize (u:O)).snd

private theorem tangent_mul (u v : U) : tangent (u*v)=
    (residueUnit u:S)*tangent v+(residueUnit v:S)*tangent u := by
  change (specialize ((u:O)*(v:O))).snd=_
  rw [map_mul,TrivSqZeroExt.snd_mul]
  change (residueUnit u:S)*tangent v+tangent u*(residueUnit v:S)=_
  ring

private def logarithm : Additive U →+ S where
  toFun u := tangent u.toMul * (↑(residueUnit u.toMul)⁻¹:S)
  map_zero' := by simp [tangent]
  map_add' u v := by
    change tangent (u.toMul*v.toMul)*_=_
    rw [tangent_mul]
    have e : residueUnit (u.toMul*v.toMul)=residueUnit u.toMul*residueUnit v.toMul := residueUnit.map_mul ..
    rw [toMul_add,e,mul_inv_rev,Units.val_mul]
    have hu := (residueUnit u.toMul).mul_inv
    have hv := (residueUnit v.toMul).mul_inv
    linear_combination (norm := ring)
      (tangent v.toMul*(↑(residueUnit v.toMul)⁻¹:S))*hu +
      (tangent u.toMul*(↑(residueUnit u.toMul)⁻¹:S))*hv

private theorem log_scale (u : U) :
    logarithm (Additive.ofMul u)*(residueUnit u:S)=tangent u := by
  change tangent u*(↑(residueUnit u)⁻¹:S)*(residueUnit u:S)=_
  rw [mul_assoc,Units.inv_mul,mul_one]

private theorem vanish_local {u : U} {y : L} (hy : embedding ((u:O):E)=y^5) :
    logarithm (Additive.ofMul u)=0 := by
  obtain ⟨s,c,hc⟩ := fifth_root_mod_five hy
  have e := congrArg specialize hc
  simp only [map_sub,map_pow,map_mul,map_ofNat,five_d,zero_mul,sub_eq_zero] at e
  change (specialize (u:O)).snd*(↑(residueUnit u)⁻¹:S)=0
  rw [e,TrivSqZeroExt.snd_pow]
  change ((5:ℕ) • ((specialize s).fst^4*(specialize s).snd))*(↑(residueUnit u)⁻¹:S)=0
  simp only [nsmul_eq_mul,Nat.cast_ofNat,five_s,zero_mul]

private theorem factor_residue (k : ℕ) (hk : k.Coprime 85) :
    (residueUnit (factorUnit k hk):S)=1-t^k := by
  change (specialize (factorUnit k hk : O)).fst=_
  simp only [factorUnit,IsUnit.unit_spec,map_sub,map_one,map_pow,spec_gen,
    TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one,TrivSqZeroExt.fst_pow]
  rfl

private theorem factor_tangent (k : ℕ) (hk : k.Coprime 85) :
    tangent (factorUnit k hk)= -((k:S)*t^(k-1)) := by
  simp only [tangent,factorUnit,IsUnit.unit_spec,map_sub,map_one,map_pow,spec_gen,
    TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_one,zero_sub,TrivSqZeroExt.snd_pow,
    nsmul_eq_mul,smul_eq_mul]
  change -((k:S)*(t^(k-1)*1))=_
  rw [mul_one]

private theorem column_log (i : Fin 16) : logarithm (Additive.ofMul (minusUnit i))=
    aeval t (poly (cvec i)) := by
  let u := factorUnit (posExp i) (posCoprime i)
  let v := factorUnit (negExp i) (negCoprime i)
  have he : logarithm (Additive.ofMul (minusUnit i))=
      logarithm (Additive.ofMul u)-logarithm (Additive.ofMul v) := by
    change logarithm (Additive.ofMul (u/v))=_
    rw [ofMul_div,map_sub]
  apply ((residueUnit u).isUnit.mul (residueUnit v).isUnit).mul_right_cancel
  rw [he]
  have eq := congrArg (aeval t) (column_identity i)
  simp only [topPoly,map_sub,map_mul,map_pow,map_one,aeval_X,map_natCast] at eq
  have vanish : (aeval t P)^3=0 := (map_pow (aeval t) P 3).symm.trans mod_zero
  rw [vanish,zero_mul] at eq
  have e : (logarithm (Additive.ofMul u)-logarithm (Additive.ofMul v))*
      ((residueUnit u:S)*(residueUnit v:S)) =
      tangent u*(residueUnit v:S)-tangent v*(residueUnit u:S) := by
    linear_combination (↑(residueUnit v):S)*log_scale u-(↑(residueUnit u):S)*log_scale v
  rw [e]
  dsimp only [u,v]
  rw [factor_tangent,factor_tangent,factor_residue,factor_residue]
  linear_combination -eq

private abbrev I := Fin 16
private abbrev Vectors := I → F
private def minorMatrix : Matrix I I F := fun r i => digit (columns i) (pivots r)
private def leftInverse : Matrix I I F := fun r c => digit (inverse r) c.val
private instance : DecidablePred (fun r : I => ∀ i : I,
    (leftInverse*minorMatrix) r i=(1 : Matrix I I F) r i) := fun _ => inferInstance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem inverse_entries : ∀ r i : I,
    (leftInverse*minorMatrix) r i=(1 : Matrix I I F) r i := by decide +kernel

private def combination (v : Vectors) : F[X] := ∑ i, C (v i)*poly (cvec i)

private theorem combination_coeff (v : Vectors) (n : ℕ) : (combination v).coeff n =
    ∑ i, v i*(if n<48 then digit (columns i) n else 0) := by
  simp only [combination,finsetSum_coeff,coeff_C_mul,cvec,coeff_digits]

private theorem independent {v : Vectors} (h : aeval t (combination v)=0) : v=0 := by
  have div := AdjoinRoot.mk_eq_zero.mp ((AdjoinRoot.aeval_eq _).symm.trans h)
  have deg : M.natDegree=48 := by
    rw [M,natDegree_pow,P,natDegree_cyclotomic]
    decide
  have bound : (combination v).natDegree≤47 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [combination_coeff,show ¬n<48 by omega]
  have zero : combination v=0 := by
    by_contra nz
    have le := natDegree_le_of_dvd div nz
    omega
  have pivot_lt : ∀ i : I, pivots i<48 := by decide
  have mat : minorMatrix *ᵥ v=0 := by
    funext r
    have eq := congrArg (fun p : F[X] => p.coeff (pivots r)) zero
    simpa only [combination_coeff,pivot_lt,ite_true,coeff_zero,Matrix.mulVec,dotProduct,
      minorMatrix,Pi.zero_apply,mul_comm] using eq
  have eq := congrArg (fun c : Vectors => leftInverse *ᵥ c) mat
  simpa only [Matrix.mulVec_mulVec,Matrix.ext inverse_entries,Matrix.one_mulVec,Matrix.mulVec_zero] using eq

private def unitWord (e : I → ℤ) : U := ∏ i, minusUnit i^(e i)

/-- An exact local fifth root forces each signed exponent in a word in the
sixteen conductor-85 units to be divisible by five. -/
theorem exponents_of_local_root (e : Fin 16 → ℤ) {y : L}
    (hy : embedding (((∏ i, minusUnit i^(e i)):U):O)=y^5) : ∀ i, (5:ℤ) ∣ e i := by
  have h := vanish_local hy
  simp only [ofMul_prod,ofMul_zpow,map_sum,map_zsmul,column_log] at h
  have hz : aeval t (combination (fun i => (e i:F)))=0 := by
    simpa only [combination,map_sum,map_mul,map_intCast,zsmul_eq_mul] using h
  have eq := independent hz
  intro i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun eq i)

private theorem is_word {u : U} (hu : u∈negativeUnits) : ∃ e, u=unitWord e := by
  apply Subgroup.closure_induction (p:=fun g _ => ∃ e, g=unitWord e) _ _ _ _ hu
  · rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if i=j then 1 else 0,?_⟩
    simp [unitWord,apply_ite]
  · exact ⟨0,by simp [unitWord]⟩
  · rintro a b _ _ ⟨e,rfl⟩ ⟨f,rfl⟩
    exact ⟨e+f,by simp [unitWord,zpow_add,Finset.prod_mul_distrib]⟩
  · rintro a _ ⟨e,rfl⟩
    exact ⟨-e,by simp [unitWord]⟩

/-- On the subgroup used in the descent, fifth powers in the actual local
field have fifth roots in the original global unit subgroup. -/
theorem negative_local_to_global {u : U} (hu : u∈negativeUnits) {y : L}
    (hy : embedding ((u:O):E)=y^5) : ∃ w : U, w∈negativeUnits ∧ u=w^5 := by
  obtain ⟨e,rfl⟩ := is_word hu
  have hd := exponents_of_local_root e hy
  refine ⟨unitWord (fun i => e i/5),?_,?_⟩
  · exact negativeUnits.prod_mem (fun i _ =>
      negativeUnits.zpow_mem (Subgroup.subset_closure ⟨i,rfl⟩) _)
  · rw [unitWord,unitWord,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    change minusUnit i^e i=(minusUnit i^(e i/5))^(5:ℤ)
    rw [←zpow_mul,Int.ediv_mul_cancel (hd i)]

private theorem divide_representative {K K' : Type*} [Field K] [Field K'] (f : K →+* K')
    {a w : K} {y : K'} (hw : w≠0) (h : f (a*w^5)=y^5) : f a=(y/f w)^5 := by
  rw [div_pow,eq_div_iff (pow_ne_zero 5 ((map_ne_zero f).mpr hw))]
  simpa only [map_mul,map_pow] using h

/-- Transfer from the subgroup to any global fifth-power class represented
by it, including zero. -/
theorem representative_local_to_global {x : E} {y : L}
    (rep : ∃ (u : U) (w : E), u∈negativeUnits ∧ x=(u:O) • w^5)
    (hy : embedding x=y^5) : ∃ g : E, x=g^5 := by
  obtain ⟨u,w,mem,hr⟩ := rep
  rw [Algebra.smul_def] at hr
  by_cases hw : w=0
  · exact ⟨0,by simpa only [hw,zero_pow (by decide : 5≠0),mul_zero] using hr⟩
  have he := divide_representative embedding.toRingHom hw (hr ▸ hy)
  obtain ⟨v,_,hv⟩ := negative_local_to_global (u:=u) (y:=y/embedding w) mem he
  refine ⟨algebraMap O E (v:O)*w,?_⟩
  simpa only [hv,Units.val_pow_eq_pow_val,map_pow,mul_pow] using hr

open SeventeenKummerEvaluation

private theorem root_of_square {K : Type*} [Field K] {a r d : K} (ha : a≠0)
    (sq : a^2=r*d^5) : a=r^3*(d^3/a)^5 := by
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 5 ha)]
  calc
    a*a^5=(a^2)^3 := by ring
    _=(r*d^5)^3 := by rw [sq]
    _=r^3*(d^3)^5 := by ring

/-- The ordinary single-factor value has a representative in the same
sixteen-unit subgroup as the ratio of its two signed factors. -/
theorem descent_representative (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (twist : Twist) {u v : E[X]}
    (mon : u.Monic) (deg : u.natDegree≤2) (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (curve : u ∣ X^5+C ((branch twist)^2)-v^2) :
    ∃ (r : U) (w : E), r∈negativeUnits ∧ value u v (branch twist)=(r:O) • w^5 := by
  let a := value u v (branch twist)
  let b := value u v (-branch twist)
  let c := (-1:E)^u.natDegree*u.coeff 0
  have hp : a*b=c^5 := product_eq_fifth mon (branch twist) curve
  have cn : c≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (avoids_branch twist jv curve)
  have nz : a*b≠0 := hp ▸ pow_ne_zero _ cn
  obtain ⟨r,w,mem,hr⟩ := descent_negative_unit hS hR twist mon deg ju jv curve
  rw [Algebra.smul_def] at hr
  change a/b=algebraMap O E (r:O)*w^5 at hr
  have sq : a^2=algebraMap O E (r:O)*(w*c)^5 := by
    rw [mul_pow,←mul_assoc,←hr,←hp]
    field_simp [right_ne_zero_of_mul nz]
  refine ⟨r^3,(w*c)^3/a,negativeUnits.pow_mem mem 3,?_⟩
  simpa only [Algebra.smul_def,Units.val_pow_eq_pow_val,map_pow] using
    (root_of_square (left_ne_zero_of_mul nz) sq)

/-- For all three global curves, localization detects the ordinary evaluated
descent class of every admissible reduced pair. The two ideal-theoretic
relations are the arithmetic assumptions used to get the unit representative. -/
theorem local_to_global_descent (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (twist : Twist) {u v : E[X]}
    (mon : u.Monic) (deg : u.natDegree≤2) (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (curve : u ∣ X^5+C ((branch twist)^2)-v^2) {y : L}
    (hy : embedding (value u v (branch twist))=y^5) :
    ∃ w : Eˣ, value u v (branch twist)=(w:E)^5 := by
  obtain ⟨w,hw⟩ := representative_local_to_global
    (descent_representative hS hR twist mon deg ju jv curve) hy
  have prod := product_eq_fifth mon (branch twist) curve
  have nz : value u v (branch twist)*value u v (-branch twist)≠0 := prod ▸
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (by norm_num)) (avoids_branch twist jv curve))
  have nw : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : 5≠0)] at hw
    exact left_ne_zero_of_mul nz hw
  exact ⟨Units.mk0 _ nw,hw⟩

def globalPowers := (powMonoidHom 5 : Eˣ →* Eˣ).range
abbrev GlobalClasses := Eˣ ⧸ globalPowers
abbrev globalClass := QuotientGroup.mk' globalPowers
abbrev toGlobalUnit := Units.map (algebraMap O E).toMonoidHom
abbrev toLocalUnit := Units.map embedding.toRingHom.toMonoidHom

/-- Global fifth-power classes represented by words in the sixteen ratios. -/
def unitClasses : Subgroup GlobalClasses := negativeUnits.map (globalClass.comp toGlobalUnit)

def localization : GlobalClasses →* Lˣ ⧸ SeventeenLocalDivisionPoint.fifthPowers :=
  QuotientGroup.map _ _ toLocalUnit (by
    rintro x ⟨w,rfl⟩
    exact ⟨toLocalUnit w,(map_pow toLocalUnit w 5).symm⟩)

/-- Restriction to the genuine local fifth-power class group is injective
on the global subgroup used in the descent square. -/
theorem localization_injective : Function.Injective (localization.comp unitClasses.subtype) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c hc
  obtain ⟨u,hu,he⟩ := c.property
  change globalClass (toGlobalUnit u)=c.val at he
  change localization c.val=1 at hc
  rw [←he] at hc
  change QuotientGroup.mk' SeventeenLocalDivisionPoint.fifthPowers (toLocalUnit (toGlobalUnit u))=1 at hc
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff _).mp hc
  have hy : embedding ((u:O):E)=(v:L)^5 :=
    congrArg (fun z : Lˣ => (z:L)) hv.symm
  obtain ⟨w,_,hw⟩ := negative_local_to_global hu hy
  apply Subtype.ext
  change c.val=1
  rw [←he,hw,map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨toGlobalUnit w,rfl⟩

/-- The actual restriction homomorphism with the additive conventions of the
local Jacobian interpolation theorem. -/
def restrictClasses : Additive unitClasses →+ SeventeenLocalDivisionPoint.Classes :=
  (localization.comp unitClasses.subtype).toAdditive

theorem restrictClasses_injective : Function.Injective restrictClasses := by
  intro a b hab
  apply Additive.toMul.injective
  exact localization_injective (congrArg Additive.toMul hab)

private theorem class_mem_of_rep (x : Eˣ)
    (rep : ∃ (r : U) (w : E), r∈negativeUnits ∧ (x:E)=(r:O) • w^5) :
    globalClass x∈unitClasses := by
  obtain ⟨r,w,hr,e⟩ := rep
  rw [Algebra.smul_def] at e
  have nw : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : 5≠0),mul_zero] at e
    exact x.ne_zero e
  let v := Units.mk0 w nw
  have h : x=toGlobalUnit r*v^5 := Units.ext e
  refine ⟨r,hr,?_⟩
  have hv : globalClass (v^5)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨v,rfl⟩
  change globalClass (toGlobalUnit r)=globalClass x
  rw [h,map_mul,hv]
  exact (mul_one (globalClass (toGlobalUnit r))).symm

/-- Every ordinary global descent value lies in the domain of the injective
restriction. The caller may choose any unit carrying that value. -/
theorem descent_class_mem (hS : SeventeenStickelberger.StickelbergerRelation)
    (hR : SeventeenStickelberger.RealNormRelation) (twist : Twist) {u v : E[X]}
    (mon : u.Monic) (deg : u.natDegree≤2) (ju : u.map j.toRingHom=u) (jv : v.map j.toRingHom=v)
    (curve : u ∣ X^5+C ((branch twist)^2)-v^2) {a : Eˣ}
    (ha : (a:E)=value u v (branch twist)) : globalClass a∈unitClasses := by
  apply class_mem_of_rep
  rw [ha]
  exact descent_representative hS hR twist mon deg ju jv curve

end
end Proofs.Beal.SeventeenUnitDetection
