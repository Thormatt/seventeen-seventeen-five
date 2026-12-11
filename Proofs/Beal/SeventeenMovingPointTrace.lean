module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Proofs.Beal.SeventeenReductionCharts

/-! # Differential trace at the five intersections with a moving quadratic -/

@[expose] public section
namespace Proofs.Beal.SeventeenMovingPointTrace

open Polynomial
noncomputable section
variable {K : Type*} [Field K]

private def weight (x : Fin 5 → K) (i : Fin 5) :=
  ∏ j ∈ Finset.univ.erase i, (x i-x j)

private theorem weight_ne {x : Fin 5 → K} (distinct : Function.Injective x) (i : Fin 5) :
    weight x i≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _j hj => sub_ne_zero.mpr (fun h =>
    (Finset.mem_erase.mp hj).1 (distinct h).symm))

private theorem trace_zero (x : Fin 5 → K) (distinct : Function.Injective x)
    (P : K[X]) (deg : P.degree<4) : ∑ i, P.eval (x i)/weight x i=0 := by
  have lt : P.degree < (Finset.univ : Finset (Fin 5)).card := by
    simp; exact deg.trans (by decide)
  have e := Lagrange.coeff_eq_sum (s:=Finset.univ) distinct.injOn lt
  simpa [weight,coeff_eq_zero_of_degree_lt deg] using e.symm

variable [Differential K]

/-- For a constant quintic and a varying quadratic, the two regular
differentials have zero total trace at the five moving intersections.
The abscissae and both polynomial identities live in the differential field. -/
theorem moving_trace (f L : K[X]) (x : Fin 5 → K) (distinct : Function.Injective x)
    (constant : Differential.mapCoeffs f=0) (deg : L.degree≤2)
    (roots : f-L^2=Lagrange.nodal Finset.univ x) (regular : ∀ i, 2*L.eval (x i)≠0) :
    (∑ i, Differential.deriv (x i)/(2*L.eval (x i)))=0 ∧
    (∑ i, x i*(Differential.deriv (x i)/(2*L.eval (x i))))=0 := by
  let H := Differential.mapCoeffs L
  have hdeg : H.degree≤2 := by
    apply (degree_le_iff_coeff_zero H 2).mpr
    intro n hn
    change Differential.deriv (L.coeff n)=0
    rw [(degree_le_iff_coeff_zero L 2).mp deg _ hn,map_zero]
  have differential (i : Fin 5) :
      Differential.deriv (x i)/(2*L.eval (x i))=H.eval (x i)/weight x i := by
    have root : (f-L^2).eval (x i)=0 := by
      rw [roots]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have slope : (derivative (f-L^2)).eval (x i)=weight x i := by
      rw [roots,Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i),Lagrange.eval_nodal]
      rfl
    have chain := Differential.deriv_aeval_eq (x i) (f-L^2)
    simp only [coe_aeval_eq_eval] at chain
    rw [root,map_zero,slope] at chain
    simp only [map_sub,pow_two,Derivation.leibniz,smul_eq_mul,constant,zero_sub,eval_neg,eval_add,eval_mul] at chain
    apply (div_eq_div_iff (regular i) (weight_ne distinct i)).mpr
    dsimp only [H]
    linear_combination -chain
  simp only [differential]
  constructor
  · exact trace_zero x distinct H (hdeg.trans_lt (by decide))
  · have bound : (X*H).degree<4 := (degree_mul_le ..).trans_lt (by
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_add_right hdeg 1) (by decide : (1+(2:WithBot ℕ))<4))
    simpa only [eval_mul,eval_X,mul_div_assoc] using trace_zero x distinct (X*H) bound

/-- Specialization to the actual good-model quintic. The three input
intersections and the two residual ones may all vary. -/
theorem good_model_trace (π : K) (fixed : Differential.deriv π=0) (L : K[X])
    (x : Fin 5 → K) (distinct : Function.Injective x) (deg : L.degree≤2)
    (roots : SeventeenReductionCharts.quintic 1 (C π) X 1-L^2=Lagrange.nodal Finset.univ x)
    (regular : ∀ i, 2*L.eval (x i)≠0) :
    (∑ i, Differential.deriv (x i)/(2*L.eval (x i)))=0 ∧
    (∑ i, x i*(Differential.deriv (x i)/(2*L.eval (x i))))=0 := by
  apply moving_trace _ L x distinct _ deg roots regular
  simp [SeventeenReductionCharts.quintic,Derivation.leibniz,Derivation.leibniz_pow,
    show Differential.mapCoeffs (2:K[X])=0 from Differential.mapCoeffs.map_natCast 2,fixed]


end
end Proofs.Beal.SeventeenMovingPointTrace
