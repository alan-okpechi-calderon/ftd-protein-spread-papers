/-
  Paper 2 ("Whether and where"), Part II, Section 3.3 (one whole-brain snapshot):
  Lemma II.1.1, Theorem II.1 (filter-blind identifiability) and the scaling identity behind
  Theorem II.2(a) (Theorem II.2(a) itself is `FTD.Paper2.WGraph.theorem_II_2a_ode`).
-/
import Mathlib.Analysis.Matrix.Spectrum

open Matrix

namespace FTD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Standard basis vector `e_i`. -/
abbrev e (i : n) : n → ℝ := Pi.single i 1

/-- **Lemma II.1.1.** If `H` is symmetric positive definite and `i ≠ j`,
then `H e_j` is not a scalar multiple of `e_i`. -/
theorem lemma_II_1_1 (H : Matrix n n ℝ) (hH : H.PosDef) {i j : n} (hij : i ≠ j) (c : ℝ) :
    H *ᵥ e j ≠ c • e i := by
  intro h
  have h1 := congrFun h j
  simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul, e,
    Pi.single_apply, (Ne.symm hij), if_false, mul_zero] at h1
  exact (ne_of_gt hH.diag_pos) h1

/-- The spectral filter `h(L) = U diag(h) Uᵀ` for an orthogonal eigenbasis `U` of `L`
(`h k` is the value of the filter at the `k`-th eigenvalue). -/
def filt (U : Matrix n n ℝ) (h : n → ℝ) : Matrix n n ℝ := U * diagonal h * Uᵀ

lemma filt_mul {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (a b : n → ℝ) :
    filt U a * filt U b = filt U (a * b) := by
  unfold filt
  calc U * diagonal a * Uᵀ * (U * diagonal b * Uᵀ)
      = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (a * b) * Uᵀ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]; rfl

lemma filt_one {U : Matrix n n ℝ} (hU : U * Uᵀ = 1) : filt U (fun _ => 1) = 1 := by
  unfold filt
  have : (diagonal fun _ : n => (1 : ℝ)) = 1 := rfl
  rw [this, Matrix.mul_one, hU]

lemma filt_diag (U : Matrix n n ℝ) (a : n → ℝ) (i : n) :
    filt U a i i = ∑ k, U i k ^ 2 * a k := by
  unfold filt
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply]
  ring

lemma filt_diag_pos {U : Matrix n n ℝ} (hU : U * Uᵀ = 1) {a : n → ℝ} (ha : ∀ k, 0 < a k)
    (i : n) : 0 < filt U a i i := by
  rw [filt_diag]
  have hrow : ∑ k, U i k ^ 2 = 1 := by
    have := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simpa [transpose_apply, sq] using this
  obtain ⟨k, hk⟩ : ∃ k, U i k ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    simp [hne] at hrow
  have hk2 : 0 < U i k ^ 2 := by positivity
  calc (0 : ℝ) < U i k ^ 2 * a k := mul_pos hk2 (ha k)
    _ ≤ ∑ k, U i k ^ 2 * a k :=
      Finset.single_le_sum (f := fun k => U i k ^ 2 * a k)
        (fun k _ => mul_nonneg (sq_nonneg _) (ha k).le) (Finset.mem_univ k)

/-- **Theorem II.1 (filter-blind identifiability)**, spectral form.
`U` is an orthogonal matrix of eigenvectors of `L`; `h`, `h'` are the values of two filters
at the eigenvalues, all positive. If `c h(L) e_s = c' h'(L) e_{s'}` with `c, c' ≠ 0`
then `s = s'`. -/
theorem theorem_II_1 {U : Matrix n n ℝ} (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1)
    {h h' : n → ℝ} (hh : ∀ k, 0 < h k) (hh' : ∀ k, 0 < h' k)
    {c c' : ℝ} (hc : c ≠ 0) (_hc' : c' ≠ 0) {s s' : n}
    (hy : c • (filt U h *ᵥ e s) = c' • (filt U h' *ᵥ e s')) : s = s' := by
  by_contra hne
  -- apply (1/h')(L) to both sides
  have key := congrArg (fun v => filt U (fun k => 1 / h' k) *ᵥ v) hy
  simp only [mulVec_smul, mulVec_mulVec, filt_mul hU₂] at key
  have hinv : (fun k => 1 / h' k) * h' = fun _ => (1 : ℝ) := by
    funext k; simp [ne_of_gt (hh' k)]
  rw [hinv, filt_one hU₁, one_mulVec] at key
  have hs := congrFun key s
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, e,
    Pi.single_apply, hne, if_false, mul_zero] at hs
  have hg : ∀ k, 0 < ((fun k => 1 / h' k) * h) k := by
    intro k
    have h1 := hh' k
    have h2 := hh k
    simp only [Pi.mul_apply]
    positivity
  have hpos : 0 < filt U ((fun k => 1 / h' k) * h) s s := filt_diag_pos hU₁ hg s
  exact (mul_ne_zero hc (ne_of_gt hpos)) hs

/-- **Theorem II.1** for an arbitrary real symmetric matrix `L` and filters `h, h'` defined on
the reals and positive at every eigenvalue of `L`, using Mathlib's spectral theorem. -/
theorem theorem_II_1_symm {L : Matrix n n ℝ} (hL : L.IsHermitian) {h h' : ℝ → ℝ}
    (hh : ∀ k, 0 < h (hL.eigenvalues k)) (hh' : ∀ k, 0 < h' (hL.eigenvalues k))
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) {s s' : n}
    (hy : c • (filt (hL.eigenvectorUnitary : Matrix n n ℝ) (h ∘ hL.eigenvalues) *ᵥ e s) =
      c' • (filt (hL.eigenvectorUnitary : Matrix n n ℝ) (h' ∘ hL.eigenvalues) *ᵥ e s')) :
    s = s' := by
  set U : Matrix n n ℝ := (hL.eigenvectorUnitary : Matrix n n ℝ)
  have hU := hL.eigenvectorUnitary.2
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hU
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hU
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  exact theorem_II_1 h1 h2 (fun k => hh k) (fun k => hh' k) hc hc' hy

/-- The filters in Theorem II.1 are genuinely functions of `L`: `filt` with the
eigen-decomposition of `L` and the identity function gives back `L`. -/
theorem filt_id_eq {L : Matrix n n ℝ} (hL : L.IsHermitian) :
    filt (hL.eigenvectorUnitary : Matrix n n ℝ) hL.eigenvalues = L := by
  conv_rhs => rw [hL.spectral_theorem]
  simp [filt, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, conjTranspose]
  rfl

/-- Scaling identity behind Theorem II.2(a) (the theorem itself, for solutions of the ODEs, is
`FTD.Paper2.WGraph.theorem_II_2a_ode`). For `x' = -βLx` the snapshot `x(T) = exp(-βTL) x(0)` depends on
`(β, T)` only through `βT`: `(β, T)` and `(λβ, T/λ)` give the same snapshot. -/
theorem theorem_II_2a (U : Matrix n n ℝ) (μ : n → ℝ) (x0 : n → ℝ) {β T lam : ℝ}
    (hlam : lam ≠ 0) :
    filt U (fun k => Real.exp (-(β * T) * μ k)) *ᵥ x0 =
      filt U (fun k => Real.exp (-((lam * β) * (T / lam)) * μ k)) *ᵥ x0 := by
  have : (lam * β) * (T / lam) = β * T := by field_simp
  simp [this]

end FTD
