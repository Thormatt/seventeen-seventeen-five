module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic

/-! # Interchanging the two entries of a cyclic quintic norm -/

@[expose] public section
namespace Proofs.Beal.SeventeenKummerNormSwap

open Polynomial AdjoinRoot
noncomputable section

variable {F : Type*} [Field F]

abbrev Quintic (a : F) := AdjoinRoot (X ^ 5 - C a)
abbrev gen (a : F) : Quintic a := root _

private theorem gen_pow (a : F) : gen a ^ 5 = algebraMap F _ a :=
  root_X_pow_sub_C_pow 5 a

local instance (a : F) : FiniteDimensional F (Quintic a) :=
  (powerBasis' (monic_X_pow_sub_C a (by decide : 5 ≠ 0))).finite

private theorem rank_five (a : F) : Module.finrank F (Quintic a) = 5 := by
  rw [show Module.finrank F (Quintic a) = _ from finrank_quotient_span_eq_natDegree,
    natDegree_X_pow_sub_C]

private def turn (a r : F) (hr : IsPrimitiveRoot r 5) : Quintic a ≃ₐ[F] Quintic a :=
  autAdjoinRootXPowSubC 5 a (rootsOfUnity.mkOfPowEq r hr.pow_eq_one)

private theorem turn_gen (a r : F) (hr : IsPrimitiveRoot r 5) :
    turn a r hr (gen a) = r • gen a := autAdjoinRootXPowSubC_root _ _

private theorem turn_pow_gen (a r : F) (hr : IsPrimitiveRoot r 5) (n : ℕ) :
    (turn a r hr ^ n) (gen a) = r ^ n • gen a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' (turn a r hr), AlgEquiv.mul_apply, ih, map_smul, turn_gen, smul_smul, pow_succ r]

private theorem turn_five (a r : F) (hr : IsPrimitiveRoot r 5) : turn a r hr ^ 5 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  change (turn a r hr ^ 5) (gen a) = gen a
  rw [turn_pow_gen, hr.pow_eq_one, one_smul]

/-- Compute the field norm with the five powers of the chosen rotation. -/
private theorem norm_turn (a r : F) (hr : IsPrimitiveRoot r 5)
    [H : Fact (Irreducible (X ^ 5 - C a))] (x : Quintic a) :
    algebraMap F _ (Algebra.norm F x) = ∏ i : Fin 5, (turn a r hr ^ i.val) x := by
  classical
  have roots : (primitiveRoots 5 F).Nonempty := ⟨r, (mem_primitiveRoots (by decide)).mpr hr⟩
  let : IsSplittingField F (Quintic a) (X ^ 5 - C a) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C roots H.out
  let : IsGalois F (Quintic a) := isGalois_of_isSplittingField_X_pow_sub_C roots H.out _
  let enum (i : Fin 5) := turn a r hr ^ i.val
  have inj : Function.Injective enum := by
    intro i j eq
    have eq' := congrArg (fun e : Quintic a ≃ₐ[F] Quintic a => e (gen a)) eq
    change (turn a r hr ^ i.val) (gen a) = (turn a r hr ^ j.val) (gen a) at eq'
    rw [turn_pow_gen, turn_pow_gen, Algebra.smul_def, Algebra.smul_def] at eq'
    have nz : gen a ≠ 0 := root_X_pow_sub_C_ne_zero (by decide : 1 < 5) a
    apply Fin.ext
    exact hr.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) ((algebraMap F (Quintic a)).injective (mul_right_cancel₀ nz eq'))
  have card : Fintype.card (Fin 5) = Fintype.card (Quintic a ≃ₐ[F] Quintic a) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, rank_five]
  let e := Equiv.ofBijective enum ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, card⟩)
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

private def weighted (a r : F) (hr : IsPrimitiveRoot r 5) (h : Quintic a) :
    Module.End F (Quintic a) :=
  (Algebra.lmul F _ h) * (turn a r hr).toLinearEquiv.toLinearMap

private theorem weighted_pow (a r : F) (hr : IsPrimitiveRoot r 5) (h v : Quintic a) (n : ℕ) :
    (weighted a r hr h ^ n) v =
      (∏ i ∈ Finset.range n, (turn a r hr ^ i) h) * (turn a r hr ^ n) v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (weighted a r hr h), mul_apply_eq_comp, ih, Finset.prod_range_succ,
      pow_succ (turn a r hr) n, AlgEquiv.mul_apply]
    change _ * (turn a r hr ^ n) (h * turn a r hr v) = _
    rw [map_mul, mul_assoc]

private theorem weighted_five (a r : F) (hr : IsPrimitiveRoot r 5)
    [Fact (Irreducible (X ^ 5 - C a))] (h : Quintic a) :
    weighted a r hr h ^ 5 = algebraMap F _ (Algebra.norm F h) := by
  ext v
  rw [weighted_pow, turn_five, ← Fin.prod_univ_eq_prod_range, ← norm_turn]
  exact (Algebra.smul_def _ _).symm

/-- The quotient universal property also gives a representation in a noncommutative
endomorphism ring, since polynomial coefficients act by central scalars. -/
private def action {V : Type*} [AddCommGroup V] [Module F V] (a : F) (T : Module.End F V)
    (rel : T ^ 5 = algebraMap F _ a) : Quintic a →ₐ[F] Module.End F V where
  __ := Ideal.Quotient.lift _ (aeval T).toRingHom (by
    intro p hp
    obtain ⟨j, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change aeval T ((X ^ 5 - C a) * j) = 0
    rw [map_mul, map_sub, map_pow, aeval_X, aeval_C, rel, sub_self, zero_mul])
  commutes' c := by change (aeval T) (C c) = _; rw [aeval_C]

private theorem action_gen {V : Type*} [AddCommGroup V] [Module F V] (a : F)
    (T : Module.End F V) (rel : T ^ 5 = algebraMap F _ a) :
    action a T rel (gen a) = T := aeval_X T

private def atOne {a b : F} (A : Quintic a →ₐ[F] Module.End F (Quintic b)) :
    Quintic a →ₗ[F] Quintic b where
  toFun u := A u 1
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

private theorem atOne_injective {a b : F}
    [Fact (Irreducible (X ^ 5 - C a))] [Fact (Irreducible (X ^ 5 - C b))]
    (A : Quintic a →ₐ[F] Module.End F (Quintic b)) : Function.Injective (atOne A) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u zero
  by_contra nz
  have contra := congrArg (fun l : Module.End F (Quintic b) => l 1)
    (show A u⁻¹ * A u = 1 by rw [← map_mul, inv_mul_cancel₀ nz, map_one])
  change A u⁻¹ (A u 1) = 1 at contra
  change A u 1 = 0 at zero
  rw [zero, map_zero] at contra
  exact zero_ne_one contra

/-- Multiplication by the second root conjugates the first root operator by
the inverse rotation. The generator relation extends to the whole field. -/
private theorem transport {a b r : F} (hr : IsPrimitiveRoot r 5) (h : Quintic b)
    (A : Quintic a →ₐ[F] Module.End F (Quintic b))
    (key : A (gen a) = weighted b r hr h) (u : Quintic a) (v : Quintic b) :
    gen b * A u v = A (turn a r⁻¹ hr.inv u) (gen b * v) := by
  have mem : u ∈ Algebra.adjoin F ({gen a} : Set (Quintic a)) := by
    rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  induction mem using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [turn_gen, map_smul, key, LinearMap.smul_apply]
    change gen b * (h * turn b r hr v) = r⁻¹ • (h * turn b r hr (gen b * v))
    rw [map_mul, turn_gen]
    simp only [Algebra.smul_def]
    have cancel : algebraMap F (Quintic b) r⁻¹ * algebraMap F (Quintic b) r = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (hr.ne_zero (by decide)), map_one]
    calc
      _ = (algebraMap F (Quintic b) r⁻¹ * algebraMap F (Quintic b) r) *
          (gen b * (h * turn b r hr v)) := by rw [cancel, one_mul]
      _ = _ := by ring
  | algebraMap c =>
    rw [AlgEquiv.commutes, A.commutes]
    change gen b * (c • v) = c • (gen b * v)
    rw [Algebra.smul_def, Algebra.smul_def]; ring
  | add x y _ _ ihx ihy =>
    simp only [map_add, LinearMap.add_apply, mul_add, ihx, ihy]
  | mul x y _ _ ihx ihy =>
    simp only [map_mul, mul_apply_eq_comp, ihx, ihy]

/-- Swap the radicands in a degree-five field norm. Both fifth-root extensions
are fields, and the base field contains a primitive fifth root of unity. -/
theorem norm_swap (a b r : F) (hr : IsPrimitiveRoot r 5)
    [Fact (Irreducible (X ^ 5 - C a))] [Fact (Irreducible (X ^ 5 - C b))]
    (h : Quintic b) (hn : Algebra.norm F h = a) : ∃ k : Quintic a, Algebra.norm F k = b := by
  classical
  let T := weighted b r hr h
  have rel : T ^ 5 = algebraMap F _ a := (weighted_five b r hr h).trans (congrArg _ hn)
  let A := action a T rel
  have key : A (gen a) = T := action_gen a T rel
  let E := atOne A
  have inj := atOne_injective A
  let equiv := LinearEquiv.ofInjectiveOfFinrankEq E inj ((rank_five a).trans (rank_five b).symm)
  obtain ⟨k, hk⟩ := equiv.surjective (gen b)
  change A k 1 = gen b at hk
  let S := weighted a r⁻¹ hr.inv k
  have step (u : Quintic a) : E (S u) = gen b * E u := by
    change A (k * turn a r⁻¹ hr.inv u) 1 = gen b * A u 1
    rw [mul_comm k, map_mul, mul_apply_eq_comp, hk]
    simpa only [mul_one] using (transport hr h A key u 1).symm
  have iter (n : ℕ) (u : Quintic a) : E ((S ^ n) u) = gen b ^ n * E u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' S, mul_apply_eq_comp, step, ih, ← mul_assoc, ← pow_succ']
  have fin := iter 5 1
  rw [show S ^ 5 = _ from weighted_five a r⁻¹ hr.inv k, gen_pow] at fin
  have sc (c : F) : E (c • (1 : Quintic a)) = algebraMap F (Quintic b) c := by
    rw [map_smul]
    change c • A 1 1 = _
    rw [map_one A]; change c • (1 : Quintic b) = _; rw [Algebra.smul_def, mul_one]
  change E (Algebra.norm F k • (1 : Quintic a)) = _ at fin
  have e1 : E 1 = 1 := by change A 1 1 = 1; rw [map_one A]; rfl
  rw [sc, e1, mul_one] at fin
  exact ⟨k, (algebraMap F (Quintic b)).injective fin⟩

/-- Norm of a linear factor in the fifth root. This also applies to zero
coefficients, as needed in the reverse norm formula. -/
theorem norm_linear (a r c s : F) (hr : IsPrimitiveRoot r 5)
    [Fact (Irreducible (X ^ 5 - C a))] :
    Algebra.norm F (algebraMap F (Quintic a) c - s • gen a) = c ^ 5 - s ^ 5 * a := by
  classical
  let ι := algebraMap F (Quintic a)
  have pow5 : (s • gen a) ^ 5 = ι (s ^ 5 * a) := by
    rw [Algebra.smul_def, mul_pow, gen_pow, map_mul, map_pow]
  have fac := X_pow_sub_C_eq_prod (hr.map_of_injective ι.injective) (by decide : 0 < 5) pow5
  have value := congrArg (eval (ι c)) fac
  rw [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at value
  apply ι.injective
  rw [norm_turn a r hr, map_sub, map_pow]
  rw [← Fin.prod_univ_eq_prod_range] at value
  refine Eq.trans (Finset.prod_congr rfl (fun i _ => ?_)) value.symm
  rw [map_sub, AlgEquiv.commutes, map_smul, turn_pow_gen, eval_sub, eval_X, eval_C]
  simp only [Algebra.smul_def, map_pow]
  change _ - ι s * (ι r ^ i.val * gen a) = _
  ring

end
end Proofs.Beal.SeventeenKummerNormSwap
