module

public import Proofs.Beal.SeventeenRamifiedParameter
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

/-! # The real conductor-17 field at 5 and its signed disk samples -/

@[expose] public section
namespace Proofs.Beal.SeventeenFiveCompletion

open Polynomial NumberField SeventeenTraceField SeventeenRamifiedParameter SeventeenUnitSieve

noncomputable def five : Ideal Integers := Ideal.span {(5:Integers)}
noncomputable local instance (P : Ideal Integers) [P.IsMaximal] : Field (κ P) := Ideal.Quotient.field P
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem norm_five : five.absNorm=5^8 := by
  change (Ideal.span {((5:ℕ):Integers)}).absNorm=_
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,degree_real]

/-- A root of the real trace polynomial in characteristic 5 lifts to a
primitive seventeenth root in a quadratic extension. Frobenius fixes or
inverts that root, so its square acts trivially. -/
private theorem trace_period {k : Type*} [Field k] [CharP k 5]
    (t : k) (ht : traceRelation t=0) (n : ℕ) (period : t^(5^n)=t) :
    17 ∣ (5^n)^2-1 := by
  let L := AlgebraicClosure k
  let e := algebraMap k L
  let q : L[X] := X^2-C (e t)*X+1
  have hdeg : q.degree≠0 := by
    have H : q.degree=2 := by dsimp [q]; compute_degree!
    rw [H]; decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q hdeg
  have eq : z^2-e t*z+1=0 := by simpa [q,IsRoot.def] using hz
  have nz : z≠0 := by rintro rfl; simp at eq
  have tr : e t=z+z⁻¹ := by
    apply mul_right_cancel₀ nz
    rw [add_mul,inv_mul_cancel₀ nz]
    linear_combination -eq
  have htr : traceRelation (e t)=0 := by simpa [traceRelation,map_ofNat] using congrArg e ht
  have ne : z≠1 := by
    intro H
    rw [tr,H,inv_one] at htr
    norm_num [traceRelation] at htr
    exact (by decide : ¬5 ∣ 17) ((CharP.cast_eq_zero_iff L 5 17).mp htr)
  have hpow : z^17=1 := by
    have id : (z-1)*z^8*traceRelation (z+z⁻¹)=z^17-1 := by
      unfold traceRelation
      field_simp
      ring
    rw [tr] at htr
    linear_combination (z-1)*z^8*htr-id
  let σ := iterateFrobenius L 5 n
  have hfix : σ (e t)=e t := by
    change (e t)^(5^n)=e t
    rw [←map_pow,period]
  have conj := congrArg σ eq
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,hfix] at conj
  have alt : (σ z-z)*(σ z-z⁻¹)=0 := by
    rw [tr] at conj
    linear_combination conj + (mul_inv_cancel₀ nz)
  have both : σ (σ z)=z := by
    rcases mul_eq_zero.mp alt with h|h
    · rw [sub_eq_zero.mp h,sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h,map_inv₀,sub_eq_zero.mp h,inv_inv]
  change (z^(5^n))^(5^n)=z at both
  rw [←pow_mul,←pow_two] at both
  have hn : 0<(5^n)^2 := by positivity
  have one : z^((5^n)^2-1)=1 := by
    apply mul_right_cancel₀ nz
    rw [←pow_succ,Nat.sub_add_cancel hn,one_mul,both]
  rw [←orderOf_eq_prime hpow ne]
  exact orderOf_dvd_of_pow_eq_one one

theorem at_five (P : Ideal Integers) [P.IsMaximal] (hP : (5:Integers) ∈ P) :
    P=five ∧ Nat.card (κ P)=5^8 := by
  let : CharP (κ P) 5 := (CharP.charP_iff_prime_eq_zero (R:=κ P) (by decide : Nat.Prime 5)).mpr (by
    change (5:κ P)=0
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hP))
  have le : five ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hP
  have divides := Ideal.absNorm_dvd_absNorm_of_le le
  rw [norm_five] at divides
  have nonzero : P.absNorm ≠ 0 := fun h => by simp [h] at divides
  let : Finite (κ P) := (Ideal.absNorm_ne_zero_iff P).mp nonzero
  let : Fintype (κ P) := Fintype.ofFinite _
  obtain ⟨f,_,card⟩ := FiniteField.card (κ P) 5
  have hp : P.absNorm=5^(f:ℕ) := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card,card]
  have small : (f:ℕ) ≤ 8 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<5)).mp
    exact hp ▸ Nat.le_of_dvd (by decide) divides
  let t := Ideal.Quotient.mk P integralTrace
  have ht : traceRelation t=0 := by
    simpa [t,traceRelation,map_ofNat] using congrArg (Ideal.Quotient.mk P) trace_is_root
  have period : t^(5^(f:ℕ))=t := by rw [←card]; exact FiniteField.pow_card t
  have order := trace_period t ht f period
  have cases8 : ∀ d : Fin 9, 0<d.val → 17 ∣ (5^d.val)^2-1 → d.val=8 := by decide
  have feq := cases8 ⟨f,by omega⟩ f.pos order
  change (f:ℕ)=8 at feq
  rw [feq] at hp
  refine ⟨?_,(Ideal.absNorm_eq_natCard P).symm.trans hp⟩
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr le
  have hn := congrArg Ideal.absNorm hJ
  rw [norm_five,map_mul,hp] at hn
  have top : J=⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [top,Ideal.mul_top] at hJ
  exact hJ.symm

/-- The rational prime 5 itself generates the unique maximal ideal above 5. -/
theorem five_maximal : five.IsMaximal := by
  obtain ⟨P,hP,h5⟩ := prime_above_five
  exact (at_five P h5).1 ▸ hP

instance : five.IsMaximal := five_maximal

private theorem five_mem : (5:Integers) ∈ five := Ideal.subset_span (by simp)

instance : CharP (κ five) 5 :=
  (CharP.charP_iff_prime_eq_zero (R:=κ five) (by decide : Nat.Prime 5)).mpr (by
    change (5:κ five)=0
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr five_mem))

theorem residue_size : Nat.card (κ five)=5^8 := (at_five five five_mem).2

abbrev R := LocalIntegers five
noncomputable abbrev residue := red five

theorem residue_zero_iff (v : R) : residue v=0 ↔ (5:R) ∣ v := by
  change v ∈ RingHom.ker (red five) ↔ _
  rw [AdicCompletion.ker_evalOneₐ_eq_map five five.fg_of_isNoetherianRing]
  have eq : five.map (ι five) = Ideal.span ({(5:R)} : Set R) := by
    calc
      _ = Ideal.span ((ι five) '' ({(5:Integers)} : Set Integers)) := Ideal.map_span _ _
      _ = _ := by rw [Set.image_singleton,map_ofNat]
  rw [eq,Ideal.mem_span_singleton]

theorem frobenius_eight (v : κ five) : v^(5^8)=v := by
  let : Finite (κ five) := Nat.finite_of_card_ne_zero (residue_size ▸ by decide)
  let : Fintype (κ five) := Fintype.ofFinite _
  rw [←residue_size,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card v

noncomputable def origin : R := (-(curveConstant five))^(5^7)

theorem origin_congruence : (5:R) ∣ origin^5+curveConstant five := by
  apply (residue_zero_iff _).mp
  unfold origin
  rw [map_add,map_pow,map_pow,←pow_mul,show 5^7*5=5^8 by decide,
    frobenius_eight,map_neg,neg_add_cancel]

noncomputable def radicand (T : R) := (1+origin*T^2)^5+curveConstant five*T^10

theorem radicand_residue (T : R) : residue (radicand T)=1 := by
  have h := (residue_zero_iff _).mpr origin_congruence
  rw [map_add,map_pow] at h
  simp only [radicand,map_add,map_mul,map_pow,map_one]
  rw [add_pow_char _ _ 5,one_pow,mul_pow,←pow_mul]
  linear_combination (residue T)^10*h

/-- The signed ordinate factor exists in the real octic local integers
for every integral parameter, including the unit parameters in the samples. -/
theorem unique_ordinate (T : R) : ∃! S : R, S^2=radicand T ∧ residue S=1 :=
  square_root_one five _ (radicand_residue T)

noncomputable def ordinate (T : R) : R := (unique_ordinate T).choose

theorem ordinate_spec (T : R) : (ordinate T)^2=radicand T ∧ residue (ordinate T)=1 :=
  (unique_ordinate T).choose_spec.1

theorem ordinate_even (T : R) : ordinate (-T)=ordinate T := by
  apply (unique_ordinate T).unique
  · have e : (-T)^10=T^10 := by ring
    simpa [radicand,e] using ordinate_spec (-T)
  · exact ordinate_spec T

/-- The modulo-25 square-root calculation used on the actual samples.
This denominator-free form says 2(S−1) agrees with S²−1 modulo 25. -/
theorem ordinate_mod_25 (T : R) : (25:R) ∣
    (radicand T-1)-2*(ordinate T-1) := by
  have h5 : (5:R) ∣ ordinate T-1 := (residue_zero_iff _).mp (by
    rw [map_sub,map_one,(ordinate_spec T).2,sub_self])
  have hs : (radicand T-1)-2*(ordinate T-1)=(ordinate T-1)^2 := by
    rw [←(ordinate_spec T).1]; ring
  rw [hs]
  rw [show (25:R)=(5:R)^2 by norm_num]
  exact pow_dvd_pow_of_dvd h5 2

/-- Both the point from a primitive solution and the integral samples use
the same uniquely specified ordinate in the completed octic field. -/
theorem integer_point_ordinate {a b u : ℤ} {w : Integers}
    (v : SignedParameter five origin a b u w) (hs : a+b=17^4*u^5)
    (hw : (a:Integers)^2+(b:Integers)^2+integralTrace*(a*b)=(2-integralTrace)*w^5) :
    ordinate ((u:R)*(v.unit:R))=16*((a:R)-b)*(v.unit:R)^5 := by
  obtain ⟨_,_,_,_,hu⟩ := point_on_disk five v hs hw
  exact hu _ (ordinate_spec _).1 (ordinate_spec _).2

end Proofs.Beal.SeventeenFiveCompletion
