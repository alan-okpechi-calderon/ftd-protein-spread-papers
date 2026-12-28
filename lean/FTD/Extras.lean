/-
  Further results checked by the hostile Lean referee and added to the library:
  * `filt_eigvec`: `filt` with Mathlib's eigenbasis acts as `h μ` on every eigenvector of `L`
    with eigenvalue `μ`, so it is the paper's `h(L) = Σ_k h(μ_k) P_k`, which determines it (as a matrix, independently of the chosen eigenbasis; that uniqueness is
    elementary and is not stated as a separate Lean lemma);
  * `heat_hasDerivAt`: `t ↦ K_{βt} x0` solves `x' = -β L x` (link of Theorem II.2(a) to the ODE);
  (`lemma1'`, Lemma 1 of paper 1 on `[0, t]`, now lives in FTD/ArrivalTimes.lean.)
-/
import FTD.SeedIdentifiability
import FTD.ArrivalTimes
import Mathlib.Analysis.Calculus.FDeriv.Prod

open Matrix

namespace FTD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Certificate that `filt U (h ∘ eigenvalues)` is `h(L)` in the paper's sense
`h(L) = Σ_k h(μ_k) P_k`: it acts on every eigenvector of `L` with eigenvalue `μ`
as multiplication by `h μ`.  (Basis-independent characterisation.) -/
theorem filt_eigvec {L : Matrix n n ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) {μ : ℝ} {v : n → ℝ}
    (hv : L *ᵥ v = μ • v) :
    filt (hL.eigenvectorUnitary : Matrix n n ℝ) (h ∘ hL.eigenvalues) *ᵥ v = h μ • v := by
  set U : Matrix n n ℝ := (hL.eigenvectorUnitary : Matrix n n ℝ)
  have hU := hL.eigenvectorUnitary.2
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hU
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hU
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hLd : L = filt U hL.eigenvalues := (filt_id_eq hL).symm
  -- w = Uᵀ v
  set w := Uᵀ *ᵥ v with hw
  have key : diagonal hL.eigenvalues *ᵥ w = μ • w := by
    have := congrArg (fun x => Uᵀ *ᵥ x) hv
    rw [hLd] at this
    unfold filt at this
    simp only [mulVec_mulVec, mulVec_smul] at this
    rw [show Uᵀ * (U * diagonal hL.eigenvalues * Uᵀ) = diagonal hL.eigenvalues * Uᵀ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]] at this
    rw [← mulVec_mulVec] at this
    exact this
  have key2 : diagonal (h ∘ hL.eigenvalues) *ᵥ w = h μ • w := by
    funext k
    have hk := congrFun key k
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp] at hk ⊢
    by_cases hwk : w k = 0
    · simp [hwk]
    · have : hL.eigenvalues k = μ := mul_right_cancel₀ hwk hk
      rw [this]
  have hvw : v = U *ᵥ w := by rw [hw, mulVec_mulVec, h1, one_mulVec]
  unfold filt
  rw [← mulVec_mulVec, ← hw, ← mulVec_mulVec, key2, mulVec_smul, ← hvw]


/-- `t ↦ K_{βt} x0 := filt U (exp(-βtμ)) x0` solves `x' = -β L x` when `L = filt U μ`
and `UᵀU = 1`. -/
theorem heat_hasDerivAt {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (μ : n → ℝ) (β : ℝ)
    (x0 : n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => filt U (fun k => Real.exp (-(β * t) * μ k)) *ᵥ x0)
      (-β • (filt U μ *ᵥ (filt U (fun k => Real.exp (-(β * t) * μ k)) *ᵥ x0))) t := by
  rw [mulVec_mulVec, filt_mul hU]
  have hpi : ∀ (φ : ℝ → n → ℝ) (φ' : n → ℝ),
      (∀ i, HasDerivAt (fun x => φ x i) (φ' i) t) → HasDerivAt φ φ' t := by
    intro φ φ' h
    refine hasFDerivAt_pi'.2 fun i => ?_
    convert (h i).hasFDerivAt using 1
    ext; simp
  apply hpi
  intro i
  have hform : ∀ (a : n → ℝ), (filt U a *ᵥ x0) i = ∑ k, a k * (∑ j, U i k * U j k * x0 j) := by
    intro a
    simp only [filt, mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hform, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro k _
  have he : HasDerivAt (fun t => Real.exp (-(β * t) * μ k)) (Real.exp (-(β * t) * μ k) * (-(β * μ k))) t := by
    have := (((hasDerivAt_id t).const_mul β).neg.mul_const (μ k)).exp
    convert this using 1 <;> simp [id]
  convert he.mul_const (∑ j, U i k * U j k * x0 j) using 1
  ring


end FTD
