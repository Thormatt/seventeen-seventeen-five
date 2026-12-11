module

public import Proofs.Beal.SeventeenZetaResidue
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Explicit coordinates, conductors and parity of all Dirichlet characters mod 85 -/

@[expose] public section
namespace Proofs.Beal.SeventeenCharacterCoordinates

open SeventeenZetaResidue SeventeenBernoulliProduct DirichletCharacter ZMod
open scoped Classical
noncomputable section

abbrev Character := DirichletCharacter ℂ 85
abbrev Parameter := Fin 4 × Fin 16

theorem root_order : IsPrimitiveRoot characterRoot 16 := Complex.isPrimitiveRoot_exp 16 (by decide)

private theorem gen_decompose (a : ZMod 85) (ha : IsUnit a) :
    a = 52^(logFive a.val) * 71^(logSeventeen a.val) := by
  have tab : ∀ j : Fin 85, j.val.Coprime 85 →
      (j.val : ZMod 85) = 52^(logFive j.val) * 71^(logSeventeen j.val) := by decide +kernel
  simpa using tab ⟨a.val,a.val_lt⟩ ((ZMod.isUnit_iff_coprime ..).mp
    (show IsUnit ((a.val : ℕ) : ZMod 85) by rwa [natCast_zmod_val]))

private theorem value_by_generators (χ : Character) {a : ZMod 85} (ha : IsUnit a) :
    χ a = (χ 52)^(logFive a.val) * (χ 71)^(logSeventeen a.val) := by
  calc
    _ = χ (52^(logFive a.val) * 71^(logSeventeen a.val)) := congrArg _ (gen_decompose _ ha)
    _ = _ := by rw [map_mul,map_pow,map_pow]

theorem exists_coordinates (χ : Character) : ∃ p : Parameter,
    (characterRoot^4)^p.1.val = χ 52 ∧ characterRoot^p.2.val = χ 71 := by
  let five := (root_order.pow_of_dvd (p:=4) (by decide) (by decide)).eq_pow_of_pow_eq_one
    (show (χ 52)^4=1 by rw [←map_pow,show (52:ZMod 85)^4 = 1 by decide,map_one])
  let seventeen := root_order.eq_pow_of_pow_eq_one
    (show (χ 71)^16=1 by rw [←map_pow,show (71:ZMod 85)^16 = 1 by decide,map_one])
  exact ⟨(⟨five.choose,five.choose_spec.1⟩,⟨seventeen.choose,seventeen.choose_spec.1⟩),
    five.choose_spec.2,seventeen.choose_spec.2⟩

def coordinates (χ : Character) : Parameter := (exists_coordinates χ).choose

private theorem coordinates_spec (χ : Character) :
    (characterRoot^4)^(coordinates χ).1.val = χ 52 ∧
    characterRoot^(coordinates χ).2.val = χ 71 :=
  (exists_coordinates χ).choose_spec

theorem coordinates_injective : Function.Injective coordinates := by
  intro χ ψ h
  have a := (coordinates_spec χ).1
  have b := (coordinates_spec χ).2
  rw [h,(coordinates_spec ψ).1] at a
  rw [h,(coordinates_spec ψ).2] at b
  exact MulChar.ext (fun u => by rw [value_by_generators χ u.isUnit,
    value_by_generators ψ u.isUnit,a,b])

/-- Coordinates relative to 2 mod 5 and 3 mod 17, using the same root as the exact finite sums. -/
def parameter : Character ≃ Parameter := Equiv.ofBijective coordinates
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective,by
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide⟩)

theorem generator_values (χ : Character) :
    (characterRoot^4)^(parameter χ).1.val = χ 52 ∧ characterRoot^(parameter χ).2.val = χ 71 :=
  coordinates_spec χ

def exponent (p : Parameter) (a : ℕ) :=
  (4*p.1.val*logFive a + p.2.val*logSeventeen a)%16

theorem unit_value (χ : Character) {a : ZMod 85} (ha : IsUnit a) :
    χ a = characterRoot^(exponent (parameter χ) a.val) := by
  rw [value_by_generators χ ha, ←(generator_values χ).1, ←(generator_values χ).2,
    ←pow_mul,←pow_mul,←pow_mul,←pow_add]
  have periodic (n : ℕ) : characterRoot^(n%16) = characterRoot^n := by
    rw [root_order.eq_orderOf,pow_mod_orderOf]
  exact (show characterRoot^(exponent (parameter χ) a.val) = _ by
    unfold exponent
    rw [periodic,Nat.mul_assoc]).symm

private theorem prime_conductor {d : ℕ} (hd : d ∣ 85) (g : ℕ) (hg : g.Coprime 85)
    (hg1 : (g : ZMod d) = 1) (χ : Character)
    (kernel : χ (g : ZMod 85) = 1 → ∀ u : (ZMod 85)ˣ,
      (u:ZMod 85).val ≡ 1 [MOD d] → χ u = 1) :
    χ.conductor ∣ d ↔ χ (g : ZMod 85) = 1 := by
  rw [←mem_conductorSet_iff_conductor_dvd χ hd,mem_conductorSet_iff]
  constructor
  · rintro ⟨dvd,ψ,rfl⟩
    have eq := ψ.changeLevel_eq_cast_of_dvd' dvd hg.isCoprime
    simp only [Int.cast_natCast] at eq
    rw [eq,hg1,map_one]
  · intro trivial
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    apply Units.ext
    apply kernel trivial
    have reduced := congrArg (fun v : (ZMod d)ˣ => (v:ZMod d)) (MonoidHom.mem_ker.mp hu)
    change _ = (1 : ZMod d) at reduced
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val] at reduced
    exact (ZMod.natCast_eq_natCast_iff ..).mp (reduced.trans Nat.cast_one.symm)

private theorem small_conductors (χ : Character) :
    (χ.conductor ∣ 5 ↔ χ 71 = 1) ∧ (χ.conductor ∣ 17 ↔ χ 52 = 1) := by
  constructor
  · apply prime_conductor (d:=5) (by decide) 71 (by decide) (by decide)
    intro h u hu
    have zero : logFive (u:ZMod 85).val = 0 := by
      unfold logFive
      rw [show (u:ZMod 85).val % 5 = 1 from hu]
      rfl
    change χ 71 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]
  · apply prime_conductor (d:=17) (by decide) 52 (by decide) (by decide)
    intro h u hu
    have zero : logSeventeen (u:ZMod 85).val = 0 := by
      unfold logSeventeen
      rw [show (u:ZMod 85).val % 17 = 1 from hu]
      rfl
    change χ 52 = 1 at h
    rw [value_by_generators χ u.isUnit,zero,h,pow_zero,one_pow,one_mul]

def level (p : Parameter) : ℕ :=
  (if p.1.val = 0 then 1 else 5) * (if p.2.val = 0 then 1 else 17)

/-- The true least conductor is the product of the primes with nontrivial coordinate. -/
theorem conductor_eq (χ : Character) : χ.conductor = level (parameter χ) := by
  have root4 : IsPrimitiveRoot (characterRoot^4) 4 :=
    root_order.pow_of_dvd (by decide : 4 ≠ 0) (by decide)
  have first : χ 52 = 1 ↔ (parameter χ).1.val = 0 := by
    rw [←(generator_values χ).1,←pow_zero (characterRoot^4)]
    exact ⟨root4.pow_inj (parameter χ).1.isLt (by decide),fun eq => congrArg _ eq⟩
  have second : χ 71 = 1 ↔ (parameter χ).2.val = 0 := by
    rw [←(generator_values χ).2,←pow_zero characterRoot]
    exact ⟨root_order.pow_inj (parameter χ).2.isLt (by decide),fun eq => congrArg _ eq⟩
  have a := (small_conductors χ).1.trans second
  have b := (small_conductors χ).2.trans first
  have bound := Nat.le_of_dvd (by decide : 0<85) χ.conductor_dvd_level
  have divisors : ∀ k : Fin 86, k.val ∣ 85 →
      k.val = 1 ∨ k.val = 5 ∨ k.val = 17 ∨ k.val = 85 := by decide
  obtain h|h|h|h := divisors ⟨χ.conductor,by omega⟩ χ.conductor_dvd_level <;>
    change χ.conductor = _ at h <;>
    simp only [level,←a,←b,h] <;> decide

theorem sign_value (χ : Character) :
    χ (-1) = (-1:ℂ)^((parameter χ).1.val+(parameter χ).2.val) := by
  have eq := value_by_generators χ (a:=(-1)) (by simp)
  rw [show logFive (-1:ZMod 85).val = 2 by decide,
      show logSeventeen (-1:ZMod 85).val = 8 by decide,
      ←(generator_values χ).1,←(generator_values χ).2] at eq
  rw [eq,pow_add,←eighth_power]
  congr 1 <;> simp only [←pow_mul] <;> congr 1 <;> omega

theorem odd_iff (χ : Character) : χ.Odd ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 1 := by
  rw [DirichletCharacter.Odd,sign_value,neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℂ) ≠ 1),
    Nat.odd_iff]

theorem even_iff (χ : Character) : χ.Even ↔ ((parameter χ).1.val+(parameter χ).2.val)%2 = 0 := by
  rw [DirichletCharacter.Even,sign_value,neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1),
    Nat.even_iff]

/-- Product of the actual primitive conductors, including the conductor-one character. -/
theorem conductor_product : (∏ χ : Character, χ.conductor) = 5^48 * 17^60 := by
  calc
    _ = ∏ p : Parameter, level p := Fintype.prod_equiv parameter _ _ conductor_eq
    _ = _ := by decide +kernel

end
end Proofs.Beal.SeventeenCharacterCoordinates
