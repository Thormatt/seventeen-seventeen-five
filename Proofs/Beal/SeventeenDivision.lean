module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Int.GCD

/-! # Local division and the global image for a fifth-power descent

The local and global endomorphisms are allowed to be non-scalar isogenies.
The arithmetic hypotheses are explicit fields. -/

@[expose] public section

namespace Proofs.Beal.SeventeenDivision

variable {G L S V : Type*} [AddCommGroup G] [AddCommGroup L]
  [AddCommGroup S] [AddCommGroup V]

structure DescentSquare (G L S V : Type*) [AddCommGroup G] [AddCommGroup L]
    [AddCommGroup S] [AddCommGroup V] where
  loc : G →+ L
  globalStep : G →+ G
  localStep : L →+ L
  globalClass : G →+ S
  localClass : L →+ V
  restrict : S →+ V
  step_commutes (p) : loc (globalStep p) = localStep (loc p)
  class_commutes (p) : restrict (globalClass p) = localClass (loc p)
  detect : Function.Injective restrict
  unique_local : Function.Injective localStep
  local_kernel (p) : localClass (localStep p) = 0
  global_lift (p) : globalClass p = 0 → ∃ q, globalStep q = p

variable (D : DescentSquare G L S V)

/-- A specified local preimage of a global point is itself in the global image. -/
theorem lift_step {q : L} (h : D.localStep q ∈ Set.range D.loc) :
    q ∈ Set.range D.loc := by
  obtain ⟨p, hp⟩ := h
  have hz : D.globalClass p = 0 := D.detect (by
    rw [D.class_commutes, hp, D.local_kernel, map_zero])
  obtain ⟨r, hr⟩ := D.global_lift p hz
  exact ⟨r, D.unique_local ((D.step_commutes r).symm.trans ((congrArg D.loc hr).trans hp))⟩

theorem lift_iterate (n : ℕ) (q : L)
    (h : D.localStep^[n] q ∈ Set.range D.loc) : q ∈ Set.range D.loc := by
  induction n generalizing q with
  | zero => exact h
  | succ n ih => exact lift_step D (ih _ (by simpa [Function.iterate_succ_apply] using h))

/-- A global cyclotomic unit takes multiplication by five to the fourth
iterate of the local isogeny. Only preservation of the global image is needed. -/
theorem lift_five_power (u : L →+ L)
    (hu : ∀ x ∈ Set.range D.loc, u x ∈ Set.range D.loc)
    (hfour : ∀ x : L, u (5 • x) = D.localStep^[4] x)
    (m : ℕ) (q : L) (h : (5 ^ m : ℕ) • q ∈ Set.range D.loc) :
    q ∈ Set.range D.loc := by
  induction m generalizing q with
  | zero => simpa using h
  | succ m ih =>
    have h5 : (5 : ℕ) • q ∈ Set.range D.loc := ih _ (by simpa [pow_succ, mul_smul] using h)
    exact lift_iterate D 4 q (hfour q ▸ hu _ h5)

/-- A local root with a nonzero fixed class contradicts simultaneous
global anti-invariance and five-torsion in the class group. -/
theorem fixed_class_vanishes (h : V →+ V)
    (anti : ∀ p : G, h (D.restrict (D.globalClass p)) = -D.restrict (D.globalClass p))
    {q : L} (hq : q ∈ Set.range D.loc)
    (fixed : h (D.localClass q) = D.localClass q)
    (five : (5 : ℕ) • D.localClass q = 0) : D.localClass q = 0 := by
  obtain ⟨p, rfl⟩ := hq
  set v := D.localClass (D.loc p)
  have hv : v = -v := fixed.symm.trans (by simpa [D.class_commutes, v] using anti p)
  have h2 : v + v = 0 := (congrArg (· + v) hv).trans (neg_add_cancel v)
  calc
    v = (v + v) + (v + v) + v := by rw [h2]; simp
    _ = (5 : ℕ) • v := by abel
    _ = 0 := five

/-- An explicit preimage of a point killed by a number coprime to the
multiplier. The preimage is an integer multiple of the original point. -/
theorem coprime_torsion_multiple {k n : ℕ} (cop : k.Coprime n)
    {t : L} (ann : n • t = 0) : ∃ b : ℤ, k • (b • t) = t := by
  refine ⟨k.gcdA n, ?_⟩
  have bez := Nat.gcd_eq_gcd_ab k n
  rw [cop.gcd_eq_one, Nat.cast_one] at bez
  have hn : (n : ℤ) • t = 0 := by simpa using ann
  calc
    k • (k.gcdA n • t) = ((k : ℤ) * k.gcdA n) • t := by rw [mul_smul]; simp
    _ = ((k : ℤ) * k.gcdA n + (n : ℤ) * k.gcdB n) • t := by
      rw [add_smul, mul_comm (n : ℤ), mul_smul (k.gcdB n) (n : ℤ) t, hn, smul_zero, add_zero]
    _ = t := by rw [← bez, one_smul]

/-- Correct a logarithmic preimage by torsion while keeping its local class. -/
theorem correct_torsion (c : L →+ V) (five : ∀ v : V, (5 : ℕ) • v = 0)
    {p q : L} {n m : ℕ} (cop : Nat.Coprime 5 n)
    (ann : n • (p - (5 ^ m : ℕ) • q) = 0) :
    ∃ r : L, (5 ^ m : ℕ) • r = p ∧ c r = c q := by
  set t := p - (5 ^ m : ℕ) • q
  obtain ⟨b, hb⟩ := coprime_torsion_multiple (cop.pow_left m) ann
  obtain ⟨a, ha⟩ := coprime_torsion_multiple cop ann
  have ht : c t = 0 := by
    rw [← ha, map_nsmul, five]
  refine ⟨q + b • t, ?_, ?_⟩
  · rw [smul_add, hb]
    dsimp [t]
    abel
  · rw [map_add, map_zsmul, ht, smul_zero, add_zero]

end Proofs.Beal.SeventeenDivision
