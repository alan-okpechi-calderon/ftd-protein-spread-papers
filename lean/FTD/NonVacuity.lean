/- Small instantiation checks for some formalised statements (paper 1's full non-vacuity witness
   is FTD/Instance.lean; for paper 2 the hypotheses of II.2(b),(c), II.9.1 and II.9 are not given a
   Lean witness here, though they are satisfiable mathematically). -/
import FTD.Extras
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real

open Matrix FTD

namespace FTD.NonVacuity

/-! Non-vacuity checks. -/

/-- A concrete positive definite matrix: the identity. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one

example : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e 1 ≠ (3 : ℝ) • e 0 :=
  lemma_II_1_1 _ PosDef.one (by decide) 3

/-- Path-graph Laplacian on two nodes is symmetric. -/
def L2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

lemma L2_herm : L2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L2]

/-- Hypotheses of theorem_II_1_symm are satisfiable with the heat-kernel filter and
s = s' (the conclusion direction is the content; here we check hypotheses can hold). -/
example (θ : ℝ) :
    (0:ℝ) = 0 := by
  have hh : ∀ k, 0 < (fun μ => Real.exp (-θ * μ)) (L2_herm.eigenvalues k) := fun _ => Real.exp_pos _
  have := theorem_II_1_symm (s := (0 : Fin 2)) (s' := 0) (h := fun μ => Real.exp (-θ * μ))
    (h' := fun μ => Real.exp (-θ * μ)) L2_herm hh hh (c := 1) (c' := 1)
    one_ne_zero one_ne_zero rfl
  rfl

/-- theorem_II_1 with U = 1 (orthogonal), distinct filters, gives a nontrivial instance:
the hypothesis with s ≠ s' is refuted. -/
example : ¬ ((1:ℝ) • (filt (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 2) *ᵥ e 0) =
    (2:ℝ) • (filt 1 (fun _ => 1) *ᵥ e 1)) := by
  intro hy
  have := theorem_II_1 (U := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp) (by simp)
    (fun _ => by norm_num) (fun _ => by norm_num) one_ne_zero two_ne_zero hy
  exact absurd this (by decide)

/-- lemma1 on a concrete solution: one isolated node, f = 0, constant solution u ≡ 1. -/
example (α : ℝ) (t : ℝ) := Arrival.lemma1 (V := Unit) (fun _ _ => 0) (fun _ => 0) 1 α (fun _ => 0)
  continuous_const (fun _ _ => 1) (fun _ => continuous_const)
  (fun _ t => by simpa using hasDerivAt_const t (1:ℝ)) () t

/-- lemma1 on a nonconstant solution: one node, f(u) = u, u = exp t. -/
example (α t : ℝ) := Arrival.lemma1 (V := Unit) (fun _ _ => 0) (fun _ => 0) 1 α (fun u => u)
  continuous_id (fun _ t => Real.exp t) (fun _ => Real.continuous_exp)
  (fun _ t => by simpa using Real.hasDerivAt_exp t) () t

/-- corollary3 hypotheses satisfiable: τ := thm1RHS, τlin := thm2RHS. -/
example : True := by
  have := Arrival.corollary3 (α := 1) (θ := 1/2) (hθ := 0) (κθ := 0 - Real.log (1/2))
    (W := 1) (Wχ := 1) (d := 2) one_pos (by norm_num) one_pos one_pos (by norm_num)
    (by ring) (Arrival.thm1RHS 1 0 1 2) (Arrival.thm2RHS 1 (1/2) 1 2)
    (by simpa using tendsto_const_nhds) (by simpa using tendsto_const_nhds)
  trivial

/-- Check that q 1 is σ ↦ min σ 1 (the general value q_k(k−1) = c_k is `FTD.Prop4.prop4_value`). -/
example (σ : ℝ) : Arrival.q 1 σ = min σ 1 := by
  simp [Arrival.q]

end FTD.NonVacuity
