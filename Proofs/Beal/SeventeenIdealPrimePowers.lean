module

public import Proofs.Beal.SeventeenIdealEulerFactors
public import Proofs.Beal.SeventeenIdealCount
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-! # Prime-power coefficients for the conductor-85 Dedekind zeta function -/

@[expose] public section
namespace Proofs.Beal.SeventeenIdealPrimePowers

open Ideal NumberField UniqueFactorizationMonoid SeventeenConductorSupport
open SeventeenIdealEulerFactors SeventeenIdealCount
open scoped Classical
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

private local instance primesFintype : Fintype (primesAbove p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

private theorem degree_pos : 0 < degree p := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {85} ℚ E
  rw [←(splitting p).1, Nat.pos_iff_ne_zero]
  exact Ideal.inertiaDegIn_ne_zero Gal(E/ℚ)

private def idealProduct (L : Multiset (primesAbove p)) : Ideal O :=
  (L.map Subtype.val).prod

private theorem norm_product (L : Multiset (primesAbove p)) :
    (idealProduct L).absNorm = p ^ (degree p * L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [idealProduct]
  | cons a L ih =>
    rw [show idealProduct (a ::ₘ L) = a.1 * idealProduct L by simp [idealProduct],
      map_mul, ih, prime_norm p a, Multiset.card_cons, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]

private theorem recover_factors (L : Multiset (primesAbove p)) :
    normalizedFactors (idealProduct L) = L.map Subtype.val := by
  apply normalizedFactors_prod_of_prime
  intro P hP
  obtain ⟨Q, _, rfl⟩ := Multiset.mem_map.mp hP
  have pn : (span {(p:ℤ)}) ≠ ⊥ := by simpa using (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_mem_primesOver pn Q.2)).mpr Q.2.1

private theorem product_injective : Function.Injective (idealProduct (p:=p)) := by
  intro L M h
  apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
  rw [←recover_factors L, ←recover_factors M, h]

private theorem decompose {k : ℕ} (I : normFiber E (p^k)) :
    ∃ L : Multiset (primesAbove p), idealProduct L = I.1 ∧ degree p * L.card = k := by
  have nonzero : I.1 ≠ ⊥ := by
    intro h
    have eq := I.2
    rw [h, absNorm_bot] at eq
    exact (pow_ne_zero k hp.out.ne_zero) eq.symm
  let factors := normalizedFactors I.1
  have lies (P : {P // P ∈ factors}) : P.1 ∈ primesAbove p := by
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp P.2
    refine ⟨prime, (Ideal.liesOver_span_iff prime.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr ?_⟩
    have powmem := I.1.absNorm_mem
    rw [I.2, Nat.cast_pow] at powmem
    simpa using prime.mem_of_pow_mem k (le powmem)
  let L := factors.attach.map (fun P => (⟨P.1,lies P⟩ : primesAbove p))
  have projected : L.map Subtype.val = factors := by
    rw [show L.map Subtype.val = factors.attach.map Subtype.val by simp [L, Multiset.map_map]]
    exact Multiset.attach_map_val _
  have product : idealProduct L = I.1 := by
    rw [idealProduct, projected]
    exact Ideal.prod_normalizedFactors_eq_self nonzero
  exact ⟨L, product, Nat.pow_right_injective hp.out.one_lt
    ((norm_product L).symm.trans ((congrArg Ideal.absNorm product).trans I.2))⟩

private theorem fiber_card (t : ℕ) :
    Nat.card (normFiber E (p^(degree p*t))) = Nat.card (Sym (primesAbove p) t) := by
  let f (L : Sym (primesAbove p) t) : normFiber E (p^(degree p*t)) :=
    ⟨idealProduct L.1, (norm_product L.1).trans (by rw [L.2])⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro a b eq
    exact Sym.ext (product_injective (congrArg Subtype.val eq))
  · intro I
    obtain ⟨L, eq, size⟩ := decompose I
    exact ⟨⟨L,Nat.mul_left_cancel degree_pos size⟩,Subtype.ext eq⟩

/-- The binomial coefficient determined by the number and residue degree
of the primes above p. -/
def localCoefficient (p k : ℕ) : ℕ :=
  if degree p ∣ k then
    (64 / (ramification p * degree p) + k / degree p - 1).choose (k / degree p)
  else 0

/-- Coefficient of a prime power in the actual ideal-counting series.
When the residue degree divides k, the ideals correspond to multisets
of k/f primes above p. -/
theorem prime_power_count (p k : ℕ) [Fact p.Prime] :
    Nat.card (normFiber E (p^k)) = localCoefficient p k := by
  unfold localCoefficient
  split_ifs with h
  · rw [←Nat.mul_div_cancel' h, fiber_card (k / degree p)]
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard, prime_count]
    simp [Nat.mul_div_cancel_left _ (degree_pos (p:=p))]
  · have : IsEmpty (normFiber E (p^k)) := ⟨fun I => by
      obtain ⟨L, _, size⟩ := decompose I
      exact h ⟨L.card,size.symm⟩⟩
    exact Nat.card_of_isEmpty

/-- The complete ideal-counting L-series expressed using rational
integer factorization, residue degrees and binomial coefficients. -/
theorem zeta_eq_explicit_series (s : ℂ) : dedekindZeta E s =
    LSeries (fun n => n.factorization.prod fun p k => (localCoefficient p k : ℂ)) s := by
  rw [zeta_eq_count]
  apply LSeries_congr
  intro n hn
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (count_multiplicative E) hn]
  apply Finset.prod_congr rfl
  intro p hp
  have prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨prime⟩
  simp [idealCount, prime.ne_zero, prime_power_count]

/-- With these explicit prime-power counts, coefficient comparison at
rational primes suffices to identify the full Dedekind zeta series. -/
theorem zeta_eq_of_local_counts (g : ArithmeticFunction ℂ) (hg : g.IsMultiplicative)
    (agreement : ∀ p k : ℕ, p.Prime →
      g (p^k) = (localCoefficient p k : ℂ)) (s : ℂ) : dedekindZeta E s = LSeries g s := by
  apply zeta_eq_of_prime_powers E g hg _ s
  intro p k hp
  have : Fact p.Prime := ⟨hp⟩
  rw [prime_power_count, agreement p k hp]

end
end Proofs.Beal.SeventeenIdealPrimePowers
