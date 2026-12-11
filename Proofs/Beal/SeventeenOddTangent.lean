module

public import Proofs.Beal.SeventeenRamifiedLocal

/-! # A monic fifth-power model for the unramified odd-base branch -/

@[expose] public section
namespace Proofs.Beal.SeventeenOddTangent

open NumberField SeventeenTraceField SeventeenUnitSieve SeventeenOddDescent

/-- The product of the seven circular units times the fourth power of
the ramified uniformizer is a square root of seventeen. -/
theorem circular_identity {R : Type*} [CommRing R] (t : R) (ht : traceRelation t = 0) :
    ((∏ i : Fin 7, circular t i) * (2-t)^4)^2 = 17 := by
  unfold traceRelation at ht
  have reduced : (∏ i : Fin 7, circular t i) * (2-t)^4 = -2*t^7-2*t^6+12*t^5+12*t^4-20*t^3-18*t^2+10*t+3 := by
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
    dsimp [circular]
    linear_combination (t^24-2*t^23-23*t^22+45*t^21+232*t^20-441*t^19-1349*t^18+2469*t^17+4999*t^16-8706*t^15-12322*t^14+20104*t^13+20463*t^12-30643*t^11-22681*t^10+30346*t^9+16242*t^8-18743*t^7-7053*t^6+6684*t^5+1678*t^4-1186*t^3-204*t^2+74*t+13) * ht
  rw [reduced]
  linear_combination (4*t^6+4*t^5-20*t^4-24*t^3+24*t^2+28*t-8) * ht

/-- The new numerator has a fifth power given by the original quadratic
factor scaled by 17²/(2−t). The identity is integral. -/
theorem numerator {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    ∃ W : 𝓞 K, (2-integralTrace)*W^5 =
      17^2*((a:𝓞 K)^2+(b:𝓞 K)^2+integralTrace*(a*b)) := by
  obtain ⟨_,w,hw⟩ := odd_descent hg he h17 hodd
  let U := ∏ i : Fin 7, circular integralTrace i
  refine ⟨(2-integralTrace)^3*U*w, ?_⟩
  have hid : (U*(2-integralTrace)^4)^2=17 := circular_identity _ trace_is_root
  rw [hw,← hid]
  dsimp [U]
  ring

/-- The unramified odd-base solution supplies the denominator and the exact
monic curve point. The numerator remains integral at five. -/
theorem curve_point {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1)
    (he : a^17+b^17=c^5) (h17 : ¬ (17:ℤ) ∣ a+b) (hodd : ¬ (2:ℤ) ∣ a*b) :
    ∃ (u : ℤ) (W : 𝓞 K), a+b=u^5 ∧
      (2-integralTrace)*W^5=17^2*((a:𝓞 K)^2+(b:𝓞 K)^2+integralTrace*(a*b)) ∧
      (2-realTrace)*(17*(a-b:ℤ)/(2*((u:K)^5)))^2 =
        (2-realTrace)*((W:K)/(u:K)^2)^5-17^2*(2+realTrace)/4 := by
  obtain ⟨u,_,hu,_,_,_⟩ := odd_sum_fifth hg he h17 hodd
  obtain ⟨W,hW⟩ := numerator hg he h17 hodd
  refine ⟨u,W,hu,hW,?_⟩
  have hu0 : (u:K)≠0 := by
    have hu' : u ≠ 0 := by rintro rfl; simp at hu; exact h17 (hu ▸ dvd_zero _)
    exact_mod_cast hu'
  have hs : (a:K)+b=(u:K)^5 := by exact_mod_cast hu
  have hw := congrArg (algebraMap (𝓞 K) K) hW
  simp only [map_mul,map_sub,map_ofNat,map_pow,map_add,map_intCast] at hw
  change (2-realTrace)*(W:K)^5 = 17^2*((a:K)^2+(b:K)^2+realTrace*(a*b)) at hw
  have h10 : (u:K)^10=((a:K)+b)^2 := by rw [hs]; ring
  push_cast
  field_simp [hu0]
  -- Eliminate the denominator using the fifth power of the integer sum.
  linear_combination -16 * hw + (1156*(2+realTrace))*h10

end Proofs.Beal.SeventeenOddTangent
