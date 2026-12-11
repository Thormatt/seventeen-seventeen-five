module

public import Proofs.Beal.SeventeenRegulatorCofactor
public import Proofs.Beal.SeventeenConductorUnits
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! # The complex places and orbit-unit logarithms of the conductor-85 field -/

@[expose] public section
namespace Proofs.Beal.SeventeenOrbitPlaces

open NumberField SeventeenConductorSupport SeventeenConductorUnits SeventeenRegulatorCofactor
open scoped Classical
noncomputable section

abbrev G := (ZMod 85)ˣ
abbrev H := RealExponents
abbrev S := Subgroup.zpowers (-1 : G)
local instance : AddCommGroup H := Additive.addCommGroup
local instance : Fintype H := Fintype.ofFinite _

def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 85)
theorem root_primitive : IsPrimitiveRoot root 85 := Complex.isPrimitiveRoot_exp 85 (by decide)

def phase (a : ZMod 85) : ℂ := root^a.val

private theorem root_mod (n : ℕ) : root^(n%85) = root^n := by
  simpa only [← root_primitive.eq_orderOf] using pow_mod_orderOf root n

private theorem phase_add (a b : ZMod 85) : phase (a+b) = phase a * phase b := by
  rw [phase,ZMod.val_add,root_mod,pow_add]
  rfl

theorem phase_mul (a b : ZMod 85) : phase (a*b) = phase a ^ b.val := by
  rw [phase,ZMod.val_mul,root_mod,pow_mul]
  rfl

theorem phase_conjugate (a : ZMod 85) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  have inv : phase (-a) = (phase a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←phase_add,neg_add_cancel]
    simp [phase]
  rw [inv,Complex.inv_eq_conj]
  simp [phase,norm_pow,Complex.norm_eq_one_of_pow_eq_one root_primitive.pow_eq_one (by decide)]

def exponent_class (g : G) : H := Additive.ofMul (QuotientGroup.mk' S g)

def representative (x : H) : G := (QuotientGroup.mk'_surjective S x.toMul).choose

theorem rep_class (x : H) : exponent_class (representative x) = x :=
  congrArg Additive.ofMul (QuotientGroup.mk'_surjective S x.toMul).choose_spec

theorem class_mul (g h : G) : exponent_class (g*h) = exponent_class g + exponent_class h :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' S) g h)

theorem class_eq (g h : G) :
    exponent_class g = exponent_class h ↔ g=h ∨ g=(-1)*h := by
  change (g : G ⧸ S) = h ↔ _
  rw [QuotientGroup.eq_iff_div_mem,mem_zpowers_iff_mem_range_orderOf]
  have two : orderOf (-1:G) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [two]
  simp only [Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨n,hn,he⟩
    interval_cases n <;> simp_all [eq_comm,div_eq_iff_eq_mul]
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,by rw [pow_one,eq_comm,div_eq_iff_eq_mul]⟩

def embedding (g : G) : E →ₐ[ℚ] ℂ :=
  (primitive85.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
    ⟨phase g,(mem_primitiveRoots (by decide : 0<85)).mpr
      (root_primitive.pow_of_coprime _ (ZMod.val_coe_unit_coprime _))⟩

theorem emb_root (g : G) : embedding g ζ = phase g := by
  let e := primitive85.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (by decide))
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The exponent class is taken with a minus sign to put the logarithmic
matrix in the difference convention f(b−a). -/
def place (x : H) : InfinitePlace E := InfinitePlace.mk (embedding (representative (-x))).toRingHom

private theorem phase_inj : Function.Injective phase := by
  intro a b h
  apply ZMod.val_injective
  exact root_primitive.pow_inj a.val_lt b.val_lt h

theorem place_injective : Function.Injective place := by
  intro a b h
  have rel := InfinitePlace.mk_eq_iff.mp h
  have eq : exponent_class (representative (-a)) = exponent_class (representative (-b)) := by
    apply (class_eq _ _).mpr
    rcases rel with same | conj
    · left
      apply Units.ext
      apply phase_inj
      simpa only [RingHom.congr_fun,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,emb_root] using
        RingHom.congr_fun same ζ
    · right
      have hh := RingHom.congr_fun conj ζ
      change (starRingEnd ℂ) (embedding (representative (-a)) ζ) = embedding (representative (-b)) ζ at hh
      rw [emb_root,emb_root,←phase_conjugate] at hh
      have ee := phase_inj hh
      apply Units.ext
      change _ = (-1:ZMod 85) * _
      rw [neg_one_mul,←ee,neg_neg]
  rw [rep_class,rep_class] at eq
  exact neg_injective eq

/-- All 32 archimedean places, labelled by exponents modulo sign. -/
def placeEquiv : H ≃ InfinitePlace E := Equiv.ofBijective place
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_injective,by
    rw [real_exponents_card,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero E (by decide : 2<85),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 85 E]
    decide⟩)

def orbitUnit (g : G) : U := factorUnit (g:ZMod 85).val (ZMod.val_coe_unit_coprime g)
def unitAt (b : H) : U := orbitUnit (representative b)

private theorem emb_unit (a b : G) :
    embedding a ((orbitUnit b : U) : E) = 1 - phase ((a*b:G) : ZMod 85) := by
  have val : (orbitUnit b : O) = 1-gen^(b:ZMod 85).val := IsUnit.unit_spec _
  change embedding a (algebraMap O E (orbitUnit b : O)) = _
  rw [val,map_sub,map_one,map_pow,map_sub,map_one,map_pow]
  change 1 - (embedding a ζ)^(b:ZMod 85).val = _
  rw [emb_root,Units.val_mul,phase_mul]

def logAt (x : H) : ℝ := 2 * Real.log ‖1 - phase (representative x)‖

theorem norm_invariant {a b : G} (eq : exponent_class a = exponent_class b) :
    ‖1-phase (a : ZMod 85)‖ = ‖1-phase (b : ZMod 85)‖ := by
  rcases (class_eq a b).mp eq with rfl | rfl
  · rfl
  · change ‖1-phase ((-1:ZMod 85)*(b:ZMod 85))‖ = _
    rw [neg_one_mul,phase_conjugate,←map_one (starRingEnd ℂ),←map_sub]
    simp only [map_one,Complex.norm_conj]

theorem place_mult (v : InfinitePlace E) : v.mult = 2 :=
  (IsCyclotomicExtension.Rat.isTotallyComplex E (by decide : 2<85)).isComplex v |>.mult_eq_two

/-- The genuine weighted logarithm of the unit at the indicated infinite place. -/
theorem weighted_log (a b : H) :
    (placeEquiv a).mult * Real.log (placeEquiv a (unitAt b : E)) = logAt (b-a) := by
  rw [place_mult]
  change (2:ℝ) * Real.log ‖embedding (representative (-a)) (orbitUnit (representative b) : E)‖ = _
  rw [emb_unit,logAt]
  congr 2
  apply norm_invariant
  rw [class_mul,rep_class,rep_class,rep_class]
  abel

theorem sum_logAt : ∑ b : H, logAt b = 0 := by
  have sum := NumberField.Units.sum_mult_mul_log (unitAt 0)
  rw [←placeEquiv.sum_comp] at sum
  simp only [weighted_log,zero_sub] at sum
  exact (Equiv.sum_comp (Equiv.neg H) logAt).symm.trans sum

end
end Proofs.Beal.SeventeenOrbitPlaces
