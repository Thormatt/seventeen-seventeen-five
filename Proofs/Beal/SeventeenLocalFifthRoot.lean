module

public import Proofs.Beal.SeventeenSampleCharacter
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Localization.FractionRing

/-! # The weighted fifth-power obstruction in the local descent field -/

@[expose] public section
namespace Proofs.Beal.SeventeenLocalFifthRoot
open NumberField Polynomial SeventeenTraceField SeventeenSampleCharacter
open SeventeenRamifiedParameter SeventeenFiveCompletion SeventeenOcticSamples

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
noncomputable abbrev p := modulus 5
abbrev k17 := O17 ⧸ p
noncomputable abbrev rootInt : O17 := primitive.toInteger

private theorem norm_p : p.absNorm=5^16 := by
  change (Ideal.span {((5:ℕ):O17)}).absNorm=_
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,IsCyclotomicExtension.Rat.finrank 17 C17,
    Nat.totient_prime (by decide)]

private theorem primitive_residue {D : Type*} [Field D] [CharP D 5] (f : O17 →+* D) :
    IsPrimitiveRoot (f rootInt) 17 := by
  have h := primitive.toInteger_isPrimitiveRoot
  have ne : f rootInt≠1 := by
    intro he
    have H := congrArg f (h.geom_sum_eq_zero (by decide))
    change f (∑ i ∈ Finset.range 17, rootInt^i)=f 0 at H
    simp only [map_sum,map_pow,map_zero,he,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one] at H
    exact (by decide : ¬5∣17) ((CharP.cast_eq_zero_iff D 5 17).mp H)
  have pow : (f rootInt)^17=1 := by rw [←map_pow,h.pow_eq_one,map_one]
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime pow ne)

theorem prime_and_card : p.IsMaximal ∧ Nat.card k17=5^16 := by
  have notTop : p≠⊤ := by
    intro h; have E := (Ideal.absNorm_eq_one_iff.mpr h); rw [norm_p] at E; contradiction
  obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal p notTop
  let k := O17 ⧸ P
  let : Field k := Ideal.Quotient.field P
  let : CharP k 5 := (CharP.charP_iff_prime_eq_zero (R:=k) (by decide : Nat.Prime 5)).mpr (by
    change (5:k)=0
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span (by simp) : (5:O17)∈p))))
  have divides := Ideal.absNorm_dvd_absNorm_of_le le
  rw [norm_p] at divides
  have nonzero : P.absNorm≠0 := fun e => by simp [e] at divides
  let : Finite k := (Ideal.absNorm_ne_zero_iff P).mp nonzero
  let : Fintype k := Fintype.ofFinite _
  obtain ⟨f,_,card⟩ := FiniteField.card k 5
  have eq : P.absNorm=5^(f:ℕ) := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card,card]
  have small : (f:ℕ) ≤ 16 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<5)).mp
    exact eq ▸ Nat.le_of_dvd (by decide) divides
  let z := Ideal.Quotient.mk P rootInt
  have hz := primitive_residue (D:=k) (Ideal.Quotient.mk P)
  have ord : 17 ∣ 5^(f:ℕ)-1 := hz.dvd_of_pow_eq_one _ (card ▸ FiniteField.pow_card_sub_one_eq_one z (hz.ne_zero (by decide)))
  have choices : ∀ i : Fin 17, (0 < i.val) → (17 ∣ 5 ^ i.val - 1) → i.val = 16 := by decide
  have size := choices ⟨f,by omega⟩ f.pos ord
  change (f:ℕ)=16 at size
  rw [size] at eq
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr le
  have hn := congrArg Ideal.absNorm hJ
  rw [norm_p,map_mul,eq] at hn
  have top : J=⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [top,Ideal.mul_top] at hJ
  exact ⟨hJ ▸ hP, by change Nat.card (O17 ⧸ p)=_; rw [hJ,←Ideal.absNorm_eq_natCard,eq]⟩

instance : p.IsMaximal := prime_and_card.1
noncomputable local instance : Field k17 := Ideal.Quotient.field p
private instance : CharP k17 5 := (CharP.charP_iff_prime_eq_zero (R:=k17) (by decide : Nat.Prime 5)).mpr (killed 5)
abbrev A := AdicCompletion p O17
noncomputable abbrev ρ : A →+* k17 := (AdicCompletion.evalOneₐ p).toRingHom
private noncomputable abbrev j := algebraMap O17 A
private noncomputable abbrev maximal : Ideal A := Ideal.span {(5:A)}

private theorem map_p : p.map j=maximal := by
  calc
    _ = Ideal.span (j '' ({(5:O17)} : Set O17)) := Ideal.map_span _ _
    _ = _ := by rw [Set.image_singleton,map_ofNat]

private instance : IsAdicComplete maximal A := by
  rw [←map_p]; exact AdicCompletion.isAdicComplete_self p p.fg_of_isNoetherianRing

private instance : maximal.IsMaximal := by
  rw [←map_p]; exact AdicCompletion.isMaximal_map_of_le p p le_rfl p.fg_of_isNoetherianRing

private instance : IsLocalRing A := isLocalRing_of_isAdicComplete_maximal maximal

private theorem red_unit (a : A) : IsUnit a ↔ ρ a≠0 := by
  change IsUnit a ↔ a ∉ RingHom.ker ρ
  rw [AdicCompletion.ker_evalOneₐ_eq_map p p.fg_of_isNoetherianRing,map_p,
    IsLocalRing.eq_maximalIdeal (inferInstance : maximal.IsMaximal)]
  exact IsLocalRing.notMem_maximalIdeal.symm

private theorem factored {x : A} (hx : x≠0) : ∃ n : ℕ, ∃ v : Aˣ, x=5^n*(v:A) := by
  have fin : FiniteMultiplicity (5:A) x := by
    by_contra hn
    apply hx
    apply IsHausdorff.haus' (I:=maximal)
    intro n
    rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,maximal,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact FiniteMultiplicity.not_iff_forall.mp hn n
  obtain ⟨v,hv,hu⟩ := fin.exists_eq_pow_mul_and_not_dvd
  have unit : IsUnit v := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←IsLocalRing.eq_maximalIdeal (inferInstance : maximal.IsMaximal),maximal,Ideal.mem_span_singleton]
    exact hu
  exact ⟨_,unit.unit,by simpa only [unit.unit_spec] using hv⟩

private instance : Nontrivial A := (AdicCompletion.evalOneₐ_surjective p).nontrivial
instance : CharZero A := by
  apply charZero_of_injective_algebraMap (R:=O17)
  intro x y h
  apply smul_left_injective O17 (one_ne_zero : (1:A)≠0)
  simpa [Algebra.smul_def] using h

private instance : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y he
    by_cases hx : x=0
    · exact Or.inl hx
    obtain ⟨i,v,hi⟩ := factored hx
    right
    have H : ((5:O17)^i) • ((v:A)*y)=0 := by
      rw [Algebra.smul_def,map_pow,map_ofNat,←mul_assoc,←hi,he]
    have h := (smul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))
    apply v.isUnit.mul_left_cancel
    simpa using h

instance : IsDomain A := NoZeroDivisors.to_isDomain _

instance : IsDiscreteValuationRing A := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  have prime : Prime (5:A) := (Ideal.span_singleton_prime (by norm_num)).mp (inferInstance : maximal.IsPrime)
  refine ⟨5,prime.irreducible,?_⟩
  intro x hx
  obtain ⟨n,v,he⟩ := factored hx
  exact ⟨n,v,he.symm⟩

abbrev H := FractionRing A

/-- Extension of the inclusion of the real integers to precision n. -/
noncomputable def level (n : ℕ) : Integers ⧸ five^n →+* O17 ⧸ p^n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (p^n)).comp (algebraMap Integers O17)) (by
    intro a ha
    rw [five,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change algebraMap Integers O17 a ∈ (Ideal.span {(5:O17)})^n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    simpa only [map_pow,map_ofNat] using map_dvd (algebraMap Integers O17) ha)

theorem compatible {m n : ℕ} (hmn : m≤n) :
    (Ideal.Quotient.factorPow p hmn).comp ((level n).comp (AdicCompletion.evalₐ five n).toRingHom)=
      (level m).comp (AdicCompletion.evalₐ five m).toRingHom := by
  ext x
  obtain ⟨c,rfl⟩ := AdicCompletion.mk_surjective five Integers x
  simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,AdicCompletion.evalₐ_mk,
    level,Ideal.Quotient.lift_mk,Ideal.Quotient.factorPow,Ideal.Quotient.factor_mk]
  have close := AdicCompletion.AdicCauchySequence.mk_eq_mk hmn c
  rw [smul_eq_mul,Ideal.mul_top] at close
  exact congrArg (level m) close

/-- The inclusion into the completed conductor-17 integers at all precisions. -/
noncomputable def inclusion : R →+* A :=
  AdicCompletion.liftRingHom p (fun n => (level n).comp (AdicCompletion.evalₐ five n).toRingHom)
    (by intro m n h; exact compatible h)

theorem square_ideal : p^2=modulus 25 := by
  unfold p modulus
  rw [Ideal.span_singleton_pow]
  norm_num

noncomputable def reduce25 : A →+* Residues :=
  (Ideal.quotEquivOfEq square_ideal).toRingHom.comp (AdicCompletion.evalₐ p 2).toRingHom

theorem reduce_inclusion (v : R) : reduce25 (inclusion v)=comparison v := by
  change (Ideal.quotEquivOfEq square_ideal) (AdicCompletion.evalₐ p 2 (inclusion v))=_
  rw [inclusion,AdicCompletion.evalₐ_liftRingHom]
  change (Ideal.quotEquivOfEq square_ideal) (level 2 ((AdicCompletion.evalₐ five 2) v))=
    reduceBase ((AdicCompletion.evalₐ five 2) v)
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.evalₐ five 2) v)
  rw [←hs,level,Ideal.Quotient.lift_mk,RingHom.comp_apply,Ideal.quotEquivOfEq_mk,
    reduceBase,Ideal.Quotient.lift_mk,RingHom.comp_apply]
  case hf => intro m n h; exact compatible h

noncomputable def z17 : A := algebraMap O17 A rootInt

private theorem red_z : ρ z17=mk17 5 rootInt := rfl

private theorem root_ne_one : ρ z17≠1 := by
  rw [red_z]; exact (primitive_residue (mk17 5)).ne_one (by decide)

private theorem root_pow : (ρ z17)^17=1 := by
  rw [red_z]; exact (primitive_residue (mk17 5)).pow_eq_one

theorem one_minus_unit : IsUnit (1-z17) :=
  (red_unit _).mpr (by rw [map_sub,map_one]; exact sub_ne_zero.mpr (Ne.symm root_ne_one))

noncomputable def B : A := 16*17^4*(1+z17)*(↑one_minus_unit.unit⁻¹:A)

theorem branch_identity : (1-z17)*B=16*17^4*(1+z17) := by
  have hi : (1-z17)*(↑one_minus_unit.unit⁻¹:A)=1 := one_minus_unit.mul_val_inv
  unfold B
  linear_combination (16*17^4*(1+z17))*hi

private theorem reduction_z : reduce25 z17=root17 := by
  change (Ideal.quotEquivOfEq square_ideal) ((AdicCompletion.evalₐ p 2) (AdicCompletion.of p O17 rootInt))=_
  rw [AdicCompletion.evalₐ_of,Ideal.quotEquivOfEq_mk]
  rfl

noncomputable local instance : Algebra (ZMod 25) Residues :=
  (ZMod.castHom (ringChar.dvd (killed 25)) Residues).toAlgebra

private theorem reduction_B : reduce25 B=branch comparison root17 := by
  have quad0 : rootInt^2=algebraMap Integers O17 integralTrace*rootInt-1 := by
    apply RingOfIntegers.ext
    change zeta^2=(zeta+zeta⁻¹)*zeta-1
    rw [add_mul,inv_mul_cancel₀ (primitive.ne_zero (by decide))]
    ring
  have trace : comparison traceLift=mk17 25 (algebraMap Integers O17 integralTrace) := by
    change reduceBase ((AdicCompletion.evalₐ five 2) (AdicCompletion.of five Integers integralTrace))=_
    rw [AdicCompletion.evalₐ_of,reduceBase,Ideal.Quotient.lift_mk,RingHom.comp_apply]
  have hq : root17^2=comparison traceLift*root17-1 := by
    rw [trace]
    simpa only [root17,map_pow,map_mul,map_sub,map_one] using congrArg (mk17 25) quad0
  have h := congrArg reduce25 branch_identity
  simp only [map_sub,map_add,map_pow,map_mul,map_one,map_ofNat,reduction_z] at h
  have u := one_minus_unit.map reduce25
  rw [map_sub,map_one,reduction_z] at u
  exact u.mul_left_cancel (h.trans (branch_equations comparison root17 hq).1.symm)

noncomputable def productAt (e : ℤ) : A :=
  ((List.range 16).map (fun i => let T := sample traceLift i
    (inclusion (ordinate T)+(e:A)*B*inclusion T^5)^weight i)).prod

theorem reduction_product (e : ℤ) : reduce25 (productAt e)=value comparison root17 e := by
  simp only [productAt,value,map_list_prod,List.map_map,map_add,map_mul,
    map_pow,map_intCast,reduce_inclusion,reduction_B, Function.comp_def]

private noncomputable abbrev σ := iterateFrobenius k17 5 8

private theorem fixed (v : R) : σ (ρ (inclusion v))=ρ (inclusion v) := by
  have div : (5:R) ∣ v^(5^8)-v := (residue_zero_iff _).mp (by
    rw [map_sub,map_pow,frobenius_eight,sub_self])
  obtain ⟨a,ha⟩ := div
  have h := congrArg (ρ.comp inclusion) ha
  have zero : (5:k17)=0 := CharP.cast_eq_zero _ 5
  simp only [map_sub,map_pow,map_mul,map_ofNat,zero,zero_mul,sub_eq_zero,RingHom.comp_apply] at h
  exact h

private theorem ordinate_one (v : R) : ρ (inclusion (ordinate v))=1 := by
  obtain ⟨a,ha⟩ := (residue_zero_iff _).mp (show residue (ordinate v-1)=0 by
    rw [map_sub,map_one,(ordinate_spec _).2,sub_self])
  have h := congrArg (ρ.comp inclusion) ha
  have zero : (5:k17)=0 := CharP.cast_eq_zero _ 5
  simpa only [map_sub,map_one,map_mul,map_ofNat,zero,zero_mul,sub_eq_zero,RingHom.comp_apply] using h

private theorem anti_branch : σ (ρ B)= -(ρ B) := by
  let r := ρ z17
  have inv : σ r*r=1 := by
    change r^(5^8)*r=1
    rw [←pow_succ,show 5^8+1=17*((5^8+1)/17) by decide,pow_mul,root_pow,one_pow]
  have h := congrArg ρ branch_identity
  simp only [map_sub,map_one,map_mul,map_pow,map_ofNat,map_add] at h
  change (1-r)*ρ B=16*17^4*(1+r) at h
  have h' := congrArg σ h
  simp only [map_sub,map_one,map_mul,map_pow,map_ofNat,map_add] at h'
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm root_ne_one))
  change (1-r)*σ (ρ B)=(1-r)*-(ρ B)
  linear_combination h-r*h' - (16*17^4+σ (ρ B))*inv

theorem unit_factor (v : R) (e : ℤ) :
    IsUnit (inclusion (ordinate v)+(e:A)*B*inclusion v^5) := by
  apply (red_unit _).mpr
  rw [map_add,map_mul,map_mul,map_intCast,map_pow,ordinate_one]
  intro h
  have H := congrArg σ h
  simp only [map_add,map_one,map_mul,map_intCast,map_pow,map_zero,anti_branch,fixed] at H
  have bad : (2:k17)=0 := by linear_combination H+h
  exact (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff k17 5 2).mp bad)

theorem product_unit (e : ℤ) : IsUnit (productAt e) := by
  unfold productAt
  apply List.prod_isUnit
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (unit_factor _ e).pow _

/-- An actual fifth root in the fraction field would be integral because both
weighted products are units. Its reduction would contradict B234. -/
theorem unramified_obstruction : ¬∃ y : H, algebraMap A H (productAt (-1))=
    algebraMap A H (productAt 1)*y^5 := by
  rintro ⟨y,hy⟩
  let d := (product_unit 1).unit
  let x := productAt (-1)*(↑d⁻¹:A)
  have he : y^5=algebraMap A H x := by
    apply mul_left_cancel₀ ((product_unit 1).map (algebraMap A H)).ne_zero
    rw [←hy,←map_mul]
    have hi : productAt 1*(↑d⁻¹:A)=1 := (product_unit 1).mul_val_inv
    congr 1
    dsimp [x]
    linear_combination -productAt (-1)*hi
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=A) (K:=H)
    (by decide : 0<5) (he ▸ isIntegral_algebraMap (x:=x))
  rw [←hb,←map_pow,←map_mul] at hy
  have eq := IsFractionRing.injective A H hy
  exact actual_obstruction ⟨reduce25 b,by
    simpa only [map_mul,map_pow,reduction_product] using congrArg reduce25 eq⟩

noncomputable def ratio : H := algebraMap A H (productAt (-1))/algebraMap A H (productAt 1)

private theorem primitive_class : ¬∃ y : H, ratio=y^5 := by
  rintro ⟨y,hy⟩
  apply unramified_obstruction
  have nz := ((product_unit 1).map (algebraMap A H)).ne_zero
  refine ⟨y,?_⟩
  exact ((div_eq_iff nz).mp hy).trans (mul_comm _ _)

private theorem remove_coprime_power {F : Type*} [Field F] {v y : F} (n : ℕ)
    (hv : v≠0) (cop : n.Coprime 5) (he : v^n=y^5) : ∃ b : F, v=b^5 := by
  let a := n.gcdA 5
  let c := n.gcdB 5
  have bez : (1:ℤ)=(n:ℤ)*a+5*c := by simpa [cop.gcd_eq_one,a,c] using Nat.gcd_eq_gcd_ab n 5
  refine ⟨y^a*v^c,?_⟩
  calc
    v = v^(1:ℤ) := (zpow_one _).symm
    _ = v^((n:ℤ)*a+5*c) := congrArg (fun i : ℤ => v^i) bez
    _ = (y^a*v^c)^5 := by
      rw [zpow_add₀ hv,zpow_mul,zpow_natCast,he,mul_pow,zpow_mul]
      have commute (x : F) (j : ℤ) : (x^5)^j=(x^j)^5 := by
        simpa only [zpow_natCast] using (show (x^((5:ℕ):ℤ))^j=(x^j)^((5:ℕ):ℤ) by
          rw [←zpow_mul,←zpow_mul,mul_comm])
      rw [commute,show v^(5:ℤ)=v^(5:ℕ) from zpow_natCast _ _,commute]

/-- Prime-to-five extension degrees and nonzero powers modulo five preserve
the local obstruction. The proof takes the field norm of a hypothetical root. -/
theorem persists {L : Type*} [Field L] [Algebra H L] [FiniteDimensional H L]
    (deg : (Module.finrank H L).Coprime 5) (s : ℕ) (hs : s.Coprime 5) :
    ¬∃ y : L, (algebraMap H L ratio)^s=y^5 := by
  rintro ⟨y,hy⟩
  have hz : ratio≠0 := div_ne_zero ((product_unit (-1)).map (algebraMap A H)).ne_zero
    ((product_unit 1).map (algebraMap A H)).ne_zero
  have h := congrArg (Algebra.norm H) hy
  rw [map_pow,map_pow,Algebra.norm_algebraMap,←pow_mul] at h
  exact primitive_class (remove_coprime_power _ hz (deg.mul_left hs) h)

/-- The actual extension obtained by adjoining the fifth roots of unity.
The cyclotomic polynomial bounds the degree by four, sufficient for the norm. -/
theorem cyclotomic_obstruction (s : ℕ) (hs : ¬5 ∣ s) :
    ¬∃ y : CyclotomicField 5 H, (algebraMap H (CyclotomicField 5 H) ratio)^s=y^5 := by
  let L := CyclotomicField 5 H
  let : IsCyclotomicExtension {5} H L := CyclotomicField.isCyclotomicExtension 5 H
  let : FiniteDimensional H L := IsCyclotomicExtension.finiteDimensional {5} H L
  let ξ := IsCyclotomicExtension.zeta 5 H L
  have hx := IsCyclotomicExtension.zeta_spec 5 H L
  have hroot : (aeval ξ) (cyclotomic 5 H)=0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hx.isRoot_cyclotomic (by decide)
  have dim : Module.finrank H L ≤ 4 := by
    rw [(hx.powerBasis H).finrank,IsPrimitiveRoot.powerBasis_dim]
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd H ξ hroot) (cyclotomic_ne_zero 5 H)
    simpa only [natDegree_cyclotomic,show (5:ℕ).totient=4 by decide] using h
  have pos : 0<Module.finrank H L := Module.finrank_pos
  have hd : ¬5 ∣ Module.finrank H L := fun e => by have := Nat.le_of_dvd pos e; omega
  exact persists (L:=L) (Nat.coprime_comm.mp ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hd))
    s (Nat.coprime_comm.mp ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hs))

end Proofs.Beal.SeventeenLocalFifthRoot
