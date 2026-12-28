/-
  Paper 2 ("Whether and where"), Part II: results beyond `SeedIdentifiability.lean`/`Extras.lean`.

  * `corollary_II_1_3`  : Corollary II.1.3 (seed, amount and age from one snapshot y = c K_θ e_s).
  * `theorem_II_2b`, `theorem_II_2c` : Theorem II.2(b), (c) (two scans a known time apart).
  * `theorem_II_2a_ode` : Theorem II.2(a) stated for solutions of the ODE (uniqueness included).
  * `lemma_II_9_1`, `theorem_II_9` : Lemma II.9.1 and Theorem II.9 (nonlinear, known parameters).

  Formalisation choices (all match §3.2 / §3.8 of the paper):
  * Network (§1 Notation, §3.2): finite type `n` of regions, weights `w i j = w j i ≥ 0`.
    The paper also has `w i i = 0`; it is not needed (the diagonal cancels in `L = D − W`),
    so it is not assumed — the statements are therefore slightly more general.
  * `L = D − W` with `D = diag(Σ_j w i j)` (`WGraph.lap`).
  * Connectedness (§3.2 "connected weighted undirected graph"): every two regions are joined
    by a chain of edges of positive weight (`WGraph.Connected`, via `Relation.ReflTransGen`).
    We *prove* from it that the kernel of `L` is spanned by `1` (`WGraph.lap_ker`), as the paper
    states in §3.2; nothing about the kernel is assumed.
  * `n ≥ 2` is `[Nontrivial n]` (paper: "n ≥ 2 regions").
  * The heat kernel `K_θ = Σ_k e^{−θμ_k} P_k` is `filt U (exp(−θ μ))` with Mathlib's orthonormal
    eigenbasis of `L` (as in `SeedIdentifiability.lean`); `K_eq_exp` proves `K_θ = exp(−θL)`
    (matrix exponential), so it is the paper's `e^{−θL}` independently of the basis.
  * A solution of `x' = −βLx − γx` (§3.2, Theorem II.2) is a function `x : ℝ → (n → ℝ)`
    continuous on `[0,∞)` and differentiable with the ODE at every `t > 0` (`IsLinSol`).
    We prove such a solution is `x(t) = e^{−γt} K_{βt} x(0)` (`linSol_eq`) and that this formula
    is a solution (`linSol_exists`, non-vacuity).
  * Nonlinear model (§3.8): `x' = −βLx + g(x)`, `g(x)_i = g_i(x_i)`, each `g_i` is `C¹`
    with `g_i(0) = 0`; the paper assumes the box `X = [0,M]^n` forward invariant and solutions
    from `X` global: we take solutions on `[0,∞)` staying in `X` (`IsNonlinSol`), which is exactly
    what these assumptions provide; `Φ_T(c e_s)` is the value at `T` of a solution with
    `x(0) = c e_s` (the flow is well defined by `ODE` uniqueness, which we prove where used).
  * Amounts and rates: where the paper has `c > 0` (resp. `β > 0`, `T > 0`) we assume only what
    the proof uses (`c ≠ 0`, `0 ≤ T`, ...), each such hypothesis is implied by the paper's.
-/
import FTD.Extras
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix Set Filter Topology

namespace FTD.Paper2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A weighted undirected graph on the regions `n` (paper §3.2): symmetric nonnegative weights. -/
structure WGraph (n : Type*) where
  w : n → n → ℝ
  symm : ∀ i j, w i j = w j i
  nonneg : ∀ i j, 0 ≤ w i j

namespace WGraph

variable (G : WGraph n)

/-- Weighted degree `d_i = Σ_j w_ij`. -/
def deg (i : n) : ℝ := ∑ j, G.w i j

/-- Combinatorial Laplacian `L = D − W` (paper §1 Notation, §3.2). -/
def lap : Matrix n n ℝ := diagonal G.deg - Matrix.of G.w

/-- Connectedness: any two regions are joined by a chain of positive-weight edges. -/
def Connected : Prop := ∀ i j : n, Relation.ReflTransGen (fun a b => 0 < G.w a b) i j

lemma lap_mulVec_apply (v : n → ℝ) (i : n) :
    (G.lap *ᵥ v) i = G.deg i * v i - ∑ j, G.w i j * v j := by
  simp only [lap, mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma lap_isHermitian : G.lap.IsHermitian := by
  ext i j
  simp only [lap, conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply]
  rw [G.symm j i]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `L 1 = 0`. -/
lemma lap_mulVec_one : G.lap *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  funext i; simp [lap_mulVec_apply, deg]

/-- `2 vᵀ L v = Σ_{i,j} w_ij (v_i − v_j)²`. -/
lemma two_quad (v : n → ℝ) :
    2 * (v ⬝ᵥ (G.lap *ᵥ v)) = ∑ i, ∑ j, G.w i j * (v i - v j) ^ 2 := by
  have hs : ∑ i, ∑ j, G.w i j * v j ^ 2 = ∑ i, ∑ j, G.w i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm]
  have e1 : ∑ i, ∑ j, G.w i j * (v i - v j) ^ 2 =
      ∑ i, ∑ j, G.w i j * v i ^ 2 + ∑ i, ∑ j, G.w i j * v j ^ 2
        - 2 * ∑ i, ∑ j, G.w i j * v i * v j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, hs]
  simp only [dotProduct, lap_mulVec_apply, deg, Finset.mul_sum, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [← two_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- If `L v = 0` then `v` is constant along every positive-weight edge. -/
lemma eq_of_lap_zero {v : n → ℝ} (hv : G.lap *ᵥ v = 0) {i j : n} (hij : 0 < G.w i j) :
    v i = v j := by
  have h0 : ∑ i, ∑ j, G.w i j * (v i - v j) ^ 2 = 0 := by
    rw [← two_quad, hv, dotProduct_zero, mul_zero]
  have hnn : ∀ i j, 0 ≤ G.w i j * (v i - v j) ^ 2 := fun i j =>
    mul_nonneg (G.nonneg i j) (sq_nonneg _)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => hnn i j)).1 h0 i (Finset.mem_univ _)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 hrow j
    (Finset.mem_univ _)
  have : (v i - v j) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hij0 with h | h
    · exact absurd h (ne_of_gt hij)
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Kernel of `L` (paper §3.2).** On a connected graph, `L v = 0` forces `v` to be constant,
i.e. the kernel of `L` is spanned by `1`. -/
theorem lap_ker (hG : G.Connected) {v : n → ℝ} (hv : G.lap *ᵥ v = 0) (i j : n) : v i = v j := by
  induction hG i j with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (G.eq_of_lap_zero hv hbc)

/-! ### The heat kernel -/

/-- Orthonormal eigenbasis of `L` (columns), from Mathlib's spectral theorem. -/
noncomputable def U : Matrix n n ℝ := (G.lap_isHermitian.eigenvectorUnitary : Matrix n n ℝ)

/-- Eigenvalues of `L`, listed with multiplicity, matching the columns of `U`. -/
noncomputable def μ : n → ℝ := G.lap_isHermitian.eigenvalues

lemma U_mul_Ut : G.U * G.Uᵀ = 1 := by
  have := Unitary.mul_star_self_of_mem G.lap_isHermitian.eigenvectorUnitary.2
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma Ut_mul_U : G.Uᵀ * G.U = 1 := by
  have := Unitary.star_mul_self_of_mem G.lap_isHermitian.eigenvectorUnitary.2
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma lap_eq_filt : G.lap = filt G.U G.μ := (filt_id_eq G.lap_isHermitian).symm

/-- Heat kernel `K_θ = Σ_k e^{−θμ_k} P_k` (paper §3.2). -/
noncomputable def K (θ : ℝ) : Matrix n n ℝ := filt G.U (fun k => Real.exp (-θ * G.μ k))

lemma K_def (θ : ℝ) : G.K θ = filt G.U (fun k => Real.exp (-θ * G.μ k)) := rfl

/-- The heat kernel is the matrix exponential: `K_θ = e^{−θL}`. -/
theorem K_eq_exp (θ : ℝ) : G.K θ = NormedSpace.exp (-θ • G.lap) := by
  have hinv : G.U⁻¹ = G.Uᵀ := Matrix.inv_eq_left_inv G.Ut_mul_U
  have hunit : IsUnit G.U :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse G.U_mul_Ut)
  have hA : -θ • G.lap = G.U * diagonal (fun k => -θ * G.μ k) * G.U⁻¹ := by
    have hd : diagonal (fun k => -θ * G.μ k) = (-θ) • diagonal G.μ := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hinv, G.lap_eq_filt, filt, hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [hA, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, K_def, filt]
  congr 2
  rw [Pi.exp_def]
  funext k
  rw [← Real.exp_eq_exp_ℝ]

/-- `Uᵀ h(L) v = h · (Uᵀ v)` (coordinates in the eigenbasis). -/
lemma Ut_filt (a : n → ℝ) (v : n → ℝ) :
    G.Uᵀ *ᵥ (filt G.U a *ᵥ v) = fun k => a k * (G.Uᵀ *ᵥ v) k := by
  unfold filt
  rw [mulVec_mulVec, show G.Uᵀ * (G.U * diagonal a * G.Uᵀ) = diagonal a * G.Uᵀ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.Ut_mul_U, Matrix.one_mul],
    ← mulVec_mulVec]
  funext k
  rw [mulVec_diagonal]

lemma Ut_e (v : n) (k : n) : (G.Uᵀ *ᵥ e v) k = G.U v k := by
  simp [e]

lemma filt_transpose (a : n → ℝ) : (filt G.U a)ᵀ = filt G.U a := by
  simp [filt, transpose_mul, Matrix.mul_assoc]

/-- `K_θ 1 = 1`. -/
lemma K_mulVec_one (θ : ℝ) : G.K θ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  have h := filt_eigvec G.lap_isHermitian (fun x => Real.exp (-θ * x))
    (μ := 0) (v := fun _ => (1 : ℝ)) (by rw [G.lap_mulVec_one, zero_smul])
  calc G.K θ *ᵥ (fun _ => (1 : ℝ))
      = filt G.U ((fun x => Real.exp (-θ * x)) ∘ G.lap_isHermitian.eigenvalues) *ᵥ
          (fun _ => (1 : ℝ)) := rfl
    _ = _ := h
    _ = fun _ => 1 := by funext i; simp

/-- **(F2)** `1ᵀ K_θ = 1ᵀ`: the total amount is conserved, `Σ_i (K_θ v)_i = Σ_i v_i`. -/
theorem sum_K_mulVec (θ : ℝ) (v : n → ℝ) : ∑ i, (G.K θ *ᵥ v) i = ∑ i, v i := by
  have h1 : (fun _ => (1 : ℝ)) ᵥ* G.K θ = fun _ => 1 := by
    rw [← mulVec_transpose, K_def, filt_transpose, ← K_def, K_mulVec_one]
  have := dotProduct_mulVec (fun _ => (1 : ℝ)) (G.K θ) v
  rw [h1] at this
  simpa [dotProduct] using this

/-- The amount is read off the snapshot: if `y = c K_θ e_s` then `c = 1ᵀ y` (proof of
Corollary II.1.3, via (F2)). -/
theorem amount_eq_sum (θ c : ℝ) (s : n) : ∑ i, (c • (G.K θ *ᵥ e s)) i = c := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_K_mulVec]
  simp [e]

/-- On a connected graph with `n ≥ 2`, every `e_s` has a nonzero component along some
eigenvector with nonzero eigenvalue ("`P_k e_s ≠ 0` for some `k ≥ 2`", proof of Cor. II.1.3). -/
lemma exists_mode [Nontrivial n] (hG : G.Connected) (s : n) :
    ∃ k, G.μ k ≠ 0 ∧ G.U s k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hL : G.lap *ᵥ e s = 0 := by
    rw [G.lap_eq_filt]
    unfold filt
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have : diagonal G.μ *ᵥ (G.Uᵀ *ᵥ e s) = 0 := by
      funext k
      rw [mulVec_diagonal, Ut_e, Pi.zero_apply]
      by_cases hk : G.μ k = 0
      · rw [hk, zero_mul]
      · rw [hcon k hk, mul_zero]
    rw [this, mulVec_zero]
  obtain ⟨t, hts⟩ := exists_ne s
  have := G.lap_ker hG hL s t
  simp [e, hts] at this

/-- **Corollary II.1.3 (seed, amount and age).** On a connected network with `n ≥ 2` regions,
the pure-diffusion snapshot `y = c K_θ e_s` determines `(s, c, θ)`: two triples giving the same
snapshot are equal. (Paper: `c > 0`, `θ = βT > 0`; only `c, c' ≠ 0` is needed.) -/
theorem corollary_II_1_3 [Nontrivial n] (hG : G.Connected) {c c' θ θ' : ℝ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {s s' : n} (hy : c • (G.K θ *ᵥ e s) = c' • (G.K θ' *ᵥ e s')) :
    s = s' ∧ c = c' ∧ θ = θ' := by
  -- seed: Theorem II.1 with the positive filters `exp(−θ ·)`, `exp(−θ' ·)`
  have hs : s = s' :=
    theorem_II_1 G.U_mul_Ut G.Ut_mul_U (fun k => Real.exp_pos _) (fun k => Real.exp_pos _)
      hc hc' hy
  subst hs
  -- amount: `c = 1ᵀ y` by (F2)
  have hcc : c = c' := by
    have := congrArg (fun y : n → ℝ => ∑ i, y i) hy
    simpa only [amount_eq_sum] using this
  subst hcc
  refine ⟨rfl, rfl, ?_⟩
  -- age: compare the coordinate along an eigenvector with `μ_k ≠ 0`, `U s k ≠ 0`
  have hK : G.K θ *ᵥ e s = G.K θ' *ᵥ e s := smul_right_injective _ hc hy
  obtain ⟨k, hμ, hU⟩ := G.exists_mode hG s
  have := congrFun (congrArg (fun v => G.Uᵀ *ᵥ v) hK) k
  simp only [K_def, Ut_filt, Ut_e] at this
  have hexp := mul_right_cancel₀ hU this
  have := Real.exp_injective hexp
  have := mul_right_cancel₀ hμ this
  linarith

/-! ### Linear diffusion with clearance: solutions of `x' = −βLx − γx` -/

/-- `x` solves `x' = −βLx − γx` for `t ≥ 0`: continuous on `[0,∞)` and differentiable with the
equation at every `t > 0` (paper §3.2 and Theorem II.2(c); `γ = 0` is pure diffusion). -/
def IsLinSol (β γ : ℝ) (x : ℝ → n → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t > 0, HasDerivAt x (-β • (G.lap *ᵥ x t) - γ • x t) t

lemma U_Ut_mulVec (v : n → ℝ) : G.U *ᵥ (G.Uᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, G.U_mul_Ut, one_mulVec]

lemma Ut_injective {v w : n → ℝ} (h : G.Uᵀ *ᵥ v = G.Uᵀ *ᵥ w) : v = w := by
  rw [← G.U_Ut_mulVec v, h, G.U_Ut_mulVec]

/-- A function continuous on `[0,∞)` with zero derivative on `(0,∞)` is constant there. -/
lemma const_of_deriv_zero {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Ici 0))
    (hd : ∀ t > 0, HasDerivAt ψ 0 t) {t : ℝ} (ht : 0 ≤ t) : ψ t = ψ 0 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope ψ (fun _ => (0 : ℝ)) h
    (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1)
  have hne : t - 0 ≠ 0 := by linarith
  have := hcd.symm
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1
  · linarith
  · exact absurd h1 hne

/-- **Uniqueness and formula for the linear model.** Every solution of `x' = −βLx − γx` on
`[0,∞)` is `x(t) = e^{−γt} K_{βt} x(0)`. -/
theorem linSol_eq {β γ : ℝ} {x : ℝ → n → ℝ} (hx : G.IsLinSol β γ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-γ * t) • (G.K (β * t) *ᵥ x 0) := by
  -- coordinates in the eigenbasis
  set a : n → ℝ := fun k => -β * G.μ k - γ with ha
  have hz : ∀ k, ∀ t > 0, HasDerivAt (fun t => (G.Uᵀ *ᵥ x t) k) (a k * (G.Uᵀ *ᵥ x t) k) t := by
    intro k t ht
    have hcomp := hasDerivAt_pi.1 (hx.2 t ht)
    have hsum : HasDerivAt (fun t => ∑ j, G.Uᵀ k j * x t j)
        (∑ j, G.Uᵀ k j * (-β • (G.lap *ᵥ x t) - γ • x t) j) t :=
      HasDerivAt.fun_sum fun j _ => (hcomp j).const_mul _
    have heq : (∑ j, G.Uᵀ k j * (-β • (G.lap *ᵥ x t) - γ • x t) j) = a k * (G.Uᵀ *ᵥ x t) k := by
      have := congrFun (show G.Uᵀ *ᵥ (-β • (G.lap *ᵥ x t) - γ • x t) =
          fun k => a k * (G.Uᵀ *ᵥ x t) k by
        rw [mulVec_sub, mulVec_smul, mulVec_smul, G.lap_eq_filt, Ut_filt]
        funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha]; ring) k
      simpa [mulVec, dotProduct] using this
    rw [heq] at hsum
    simpa [mulVec, dotProduct] using hsum
  have hzc : ∀ k, ContinuousOn (fun t => (G.Uᵀ *ᵥ x t) k) (Ici 0) := by
    intro k
    have : (fun t => (G.Uᵀ *ᵥ x t) k) = fun t => ∑ j, G.Uᵀ k j * x t j := by
      funext t; simp [mulVec, dotProduct]
    rw [this]
    exact continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul ((continuous_apply j).comp_continuousOn hx.1)
  have hcoord : ∀ k, (G.Uᵀ *ᵥ x t) k = Real.exp (a k * t) * (G.Uᵀ *ᵥ x 0) k := by
    intro k
    set ψ : ℝ → ℝ := fun t => Real.exp (-(a k) * t) * (G.Uᵀ *ᵥ x t) k
    have hψc : ContinuousOn ψ (Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul (hzc k)
    have hψd : ∀ t > 0, HasDerivAt ψ 0 t := by
      intro t ht
      have he : HasDerivAt (fun t => Real.exp (-(a k) * t)) (Real.exp (-(a k) * t) * (-(a k))) t := by
        have := ((hasDerivAt_id t).const_mul (-(a k))).exp
        simpa [mul_comm] using this
      convert he.mul (hz k t ht) using 1
      ring
    have h := const_of_deriv_zero hψc hψd ht
    simp only [ψ, mul_zero, Real.exp_zero, one_mul] at h
    have : Real.exp (a k * t) * Real.exp (-(a k) * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc (G.Uᵀ *ᵥ x t) k = Real.exp (a k * t) * (Real.exp (-(a k) * t) * (G.Uᵀ *ᵥ x t) k) := by
          rw [← mul_assoc, this, one_mul]
      _ = _ := by rw [h]
  apply G.Ut_injective
  funext k
  rw [hcoord, mulVec_smul, K_def, Ut_filt]
  simp only [Pi.smul_apply, smul_eq_mul, ha]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Non-vacuity.** `t ↦ e^{−γt} K_{βt} x₀` solves `x' = −βLx − γx` with `x(0) = x₀`. -/
theorem linSol_exists (β γ : ℝ) (x0 : n → ℝ) :
    G.IsLinSol β γ (fun t => Real.exp (-γ * t) • (G.K (β * t) *ᵥ x0)) ∧
      (fun t => Real.exp (-γ * t) • (G.K (β * t) *ᵥ x0)) 0 = x0 := by
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (-γ * t) • (G.K (β * t) *ᵥ x0))
      (-β • (G.lap *ᵥ (Real.exp (-γ * t) • (G.K (β * t) *ᵥ x0)))
        - γ • (Real.exp (-γ * t) • (G.K (β * t) *ᵥ x0))) t := by
    intro t
    have hh := heat_hasDerivAt G.Ut_mul_U G.μ β x0 t
    have he : HasDerivAt (fun t => Real.exp (-γ * t)) (Real.exp (-γ * t) * (-γ)) t := by
      have := ((hasDerivAt_id t).const_mul (-γ)).exp
      simpa [mul_comm] using this
    have := he.smul hh
    convert this using 1
    · rfl
    · rw [← G.lap_eq_filt, mulVec_smul, K_def]
      module
  refine ⟨⟨fun t _ => (hd t).continuousAt.continuousWithinAt, fun t _ => hd t⟩, ?_⟩
  simp only [mul_zero, Real.exp_zero, one_smul]
  rw [K_def]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  rw [filt_one G.U_mul_Ut, one_mulVec]

lemma linSol_seed {β γ c : ℝ} {s : n} {x : ℝ → n → ℝ} (hx : G.IsLinSol β γ x)
    (hx0 : x 0 = c • e s) {t : ℝ} (ht : 0 ≤ t) :
    x t = (Real.exp (-γ * t) * c) • (G.K (β * t) *ᵥ e s) := by
  rw [G.linSol_eq hx ht, hx0, mulVec_smul, smul_smul]

/-- **Theorem II.2(a), ODE form.** For `x' = −βLx`, the parameter pairs `(β, T)` and
`(λβ, T/λ)` (`λ > 0`) give the same snapshot from the same initial state, for any solutions. -/
theorem theorem_II_2a_ode {β lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) {x x' : ℝ → n → ℝ}
    (hx : G.IsLinSol β 0 x) (hx' : G.IsLinSol (lam * β) 0 x') (h0 : x 0 = x' 0) :
    x T = x' (T / lam) := by
  rw [G.linSol_eq hx hT, G.linSol_eq hx' (div_nonneg hT hlam.le), h0]
  have : lam * β * (T / lam) = β * T := by field_simp
  rw [this]
  simp

/-- **Theorem II.2(c) (two scans, with clearance).** On a connected network with `n ≥ 2`,
let `x` solve `x' = −βLx − γx`, `x(0) = c e_s`, and `x'` solve `x' = −β'Lx − γ'x`,
`x'(0) = c' e_{s'}`. If the snapshots at `T` and `T + Δ` (known `Δ > 0`) agree with those
of `x'` at `T'` and `T' + Δ`, then `s = s'`, `c = c'`, `β = β'`, `γ = γ'`, `T = T'`.
(Paper: `β, T, c > 0`, `γ ≥ 0`; the proof uses `β, β' > 0`, `T, T' ≥ 0`, `c, c' ≠ 0`.) -/
theorem theorem_II_2c [Nontrivial n] (hG : G.Connected) {β β' γ γ' c c' T T' Δ : ℝ}
    {s s' : n} (hβ : 0 < β) (hβ' : 0 < β') (hc : c ≠ 0) (hc' : c' ≠ 0) (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (hΔ : 0 < Δ) {x x' : ℝ → n → ℝ}
    (hx : G.IsLinSol β γ x) (hx0 : x 0 = c • e s)
    (hx' : G.IsLinSol β' γ' x') (hx'0 : x' 0 = c' • e s')
    (h1 : x T = x' T') (h2 : x (T + Δ) = x' (T' + Δ)) :
    s = s' ∧ c = c' ∧ β = β' ∧ γ = γ' ∧ T = T' := by
  rw [G.linSol_seed hx hx0 hT, G.linSol_seed hx' hx'0 hT'] at h1
  rw [G.linSol_seed hx hx0 (by linarith), G.linSol_seed hx' hx'0 (by linarith)] at h2
  have hne : ∀ g t (d : ℝ), d ≠ 0 → Real.exp (-g * t) * d ≠ 0 := fun g t d hd =>
    mul_ne_zero (Real.exp_pos _).ne' hd
  obtain ⟨hs, hm1, hθ1⟩ := G.corollary_II_1_3 hG (hne _ _ _ hc) (hne _ _ _ hc') h1
  obtain ⟨-, hm2, hθ2⟩ := G.corollary_II_1_3 hG (hne _ _ _ hc) (hne _ _ _ hc') h2
  have hbb : β = β' := by
    have : β * Δ = β' * Δ := by linarith
    exact mul_right_cancel₀ hΔ.ne' this
  subst hbb
  have hTT : T = T' := mul_left_cancel₀ hβ.ne' hθ1
  subst hTT
  -- masses `m_j = c e^{−γ t_j}`
  have e2 : Real.exp (-γ * (T + Δ)) * c = Real.exp (-γ * Δ) * (Real.exp (-γ * T) * c) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have e2' : Real.exp (-γ' * (T + Δ)) * c' =
      Real.exp (-γ' * Δ) * (Real.exp (-γ' * T) * c') := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [e2, e2', hm1] at hm2
  have hgg : γ = γ' := by
    have := Real.exp_injective (mul_right_cancel₀ (hne _ _ _ hc') hm2)
    have : γ * Δ = γ' * Δ := by linarith
    exact mul_right_cancel₀ hΔ.ne' this
  subst hgg
  have hcc : c = c' := mul_left_cancel₀ (Real.exp_pos _).ne' hm1
  exact ⟨hs, hcc, rfl, rfl, rfl⟩

/-- **Theorem II.2(b) (two scans, pure diffusion).** Snapshots `x(T)`, `x(T + Δ)` with known
`Δ > 0` of `x' = −βLx`, `x(0) = c e_s`, determine `s`, `c`, `β` and `T`. -/
theorem theorem_II_2b [Nontrivial n] (hG : G.Connected) {β β' c c' T T' Δ : ℝ}
    {s s' : n} (hβ : 0 < β) (hβ' : 0 < β') (hc : c ≠ 0) (hc' : c' ≠ 0) (hT : 0 ≤ T)
    (hT' : 0 ≤ T') (hΔ : 0 < Δ) {x x' : ℝ → n → ℝ}
    (hx : G.IsLinSol β 0 x) (hx0 : x 0 = c • e s)
    (hx' : G.IsLinSol β' 0 x') (hx'0 : x' 0 = c' • e s')
    (h1 : x T = x' T') (h2 : x (T + Δ) = x' (T' + Δ)) :
    s = s' ∧ c = c' ∧ β = β' ∧ T = T' := by
  obtain ⟨h1, h2, h3, -, h5⟩ :=
    G.theorem_II_2c hG hβ hβ' hc hc' hT hT' hΔ hx hx0 hx' hx'0 h1 h2
  exact ⟨h1, h2, h3, h5⟩

/-! ### Nonlinear spread with known parameters (§3.8) -/

/-- Right-hand side `F(x) = −βLx + g(x)`, `g(x)_i = g_i(x_i)` (paper §3.8). -/
def F (β : ℝ) (g : n → ℝ → ℝ) (x : n → ℝ) : n → ℝ := -β • (G.lap *ᵥ x) + fun i => g i (x i)

/-- The box `X = [0, M]^n`. -/
def box (M : ℝ) : Set (n → ℝ) := {x | ∀ i, x i ∈ Icc 0 M}

/-- `x` is a solution of `x' = F(x)` for `t ≥ 0` that stays in `X = [0,M]^n` (paper §3.8:
`X` forward invariant, solutions from `X` exist for all `t ≥ 0`). -/
def IsNonlinSol (β : ℝ) (g : n → ℝ → ℝ) (M : ℝ) (x : ℝ → n → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ (∀ t > 0, HasDerivAt x (G.F β g (x t)) t) ∧ ∀ t ≥ 0, x t ∈ box M

lemma F_apply (β : ℝ) (g : n → ℝ → ℝ) (x : n → ℝ) (i : n) :
    G.F β g x i = -β * (G.deg i * x i - ∑ j, G.w i j * x j) + g i (x i) := by
  simp [F, lap_mulVec_apply]

omit [DecidableEq n] in
/-- `C¹` local reactions are uniformly Lipschitz on `[0, M]`. -/
lemma exists_lipschitz {g : n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) (M : ℝ) :
    ∃ K : NNReal, ∀ i, LipschitzOnWith K (g i) (Icc 0 M) := by
  have h : ∀ i, ∃ K : NNReal, LipschitzOnWith K (g i) (Icc 0 M) := fun i =>
    (hg i).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 M) isCompact_Icc
  choose K hK using h
  refine ⟨∑ i, K i, fun i => (hK i).weaken ?_⟩
  exact Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- `F` is Lipschitz on the box `X` (`g_i ∈ C¹`). -/
lemma F_lipschitz (β : ℝ) {g : n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) (M : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (G.F β g) (box M) := by
  obtain ⟨Kg, hKg⟩ := exists_lipschitz hg M
  set A : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (-β • G.lap))
  refine ⟨‖A‖₊ + Kg, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hlin : ∀ z, -β • (G.lap *ᵥ z) = A z := by
    intro z; simp [A]
  have h1 : dist (-β • (G.lap *ᵥ x)) (-β • (G.lap *ᵥ y)) ≤ ‖A‖₊ * dist x y := by
    rw [hlin, hlin]; exact A.lipschitzWith.dist_le_mul x y
  have h2 : dist (fun i => g i (x i)) (fun i => g i (y i)) ≤ Kg * dist x y := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    calc dist (g i (x i)) (g i (y i)) ≤ Kg * dist (x i) (y i) :=
          (hKg i).dist_le_mul _ (hx i) _ (hy i)
      _ ≤ Kg * dist x y := mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by positivity)
  calc dist (G.F β g x) (G.F β g y) ≤ dist (-β • (G.lap *ᵥ x)) (-β • (G.lap *ᵥ y))
        + dist (fun i => g i (x i)) (fun i => g i (y i)) := dist_add_add_le _ _ _ _
    _ ≤ ‖A‖₊ * dist x y + Kg * dist x y := add_le_add h1 h2
    _ = ↑(‖A‖₊ + Kg) * dist x y := by push_cast; ring

/-- **Lemma II.9.1 (strict positivity).** On a connected network with `β > 0`, `C¹` local
reactions with `g_i(0) = 0`, a solution staying in `X = [0,M]^n` with `x(0) ≠ 0` satisfies
`x_i(t) > 0` for all `i` and all `t > 0`. -/
theorem lemma_II_9_1 (hG : G.Connected) {β : ℝ} (hβ : 0 < β) {g : n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hg0 : ∀ i, g i 0 = 0) {M : ℝ} {x : ℝ → n → ℝ}
    (hx : G.IsNonlinSol β g M x) (hx0 : x 0 ≠ 0) {t : ℝ} (ht : 0 < t) (i : n) :
    0 < x t i := by
  obtain ⟨Kg, hKg⟩ := exists_lipschitz hg M
  -- lower bound `g_i(z) ≥ −K z` on `[0, M]`
  have hlow : ∀ j, ∀ z ∈ Icc 0 M, -(Kg : ℝ) * z ≤ g j z := by
    intro j z hz
    have h0M : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hz.1.trans hz.2⟩
    have := (hKg j).dist_le_mul z hz 0 h0M
    rw [hg0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hz.1] at this
    have := neg_abs_le (g j z)
    nlinarith
  have hnn : ∀ s ≥ 0, ∀ j, 0 ≤ x s j := fun s hs j => (hx.2.2 s hs j).1
  have hcomp : ∀ j, ContinuousOn (fun s => x s j) (Ici 0) := fun j =>
    (continuous_apply j).comp_continuousOn hx.1
  have hder : ∀ j, ∀ s > 0, HasDerivAt (fun s => x s j) (G.F β g (x s) j) s := fun j s hs =>
    hasDerivAt_pi.1 (hx.2.1 s hs) j
  by_contra hneg
  have hti : x t i = 0 := le_antisymm (not_lt.1 hneg) (hnn t ht.le i)
  -- Step 1: `x_i ≡ 0` on `[0, t]` (Gronwall: `(e^{κs} x_i)' ≥ 0`)
  set κ := β * G.deg i + Kg
  have hmono : MonotoneOn (fun s => Real.exp (κ * s) * x s i) (Ici 0) := by
    have hexpc : Continuous fun s : ℝ => Real.exp (κ * s) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (hexpc.continuousOn.mul (hcomp i))
      (f' := fun s => Real.exp (κ * s) * κ * x s i + Real.exp (κ * s) * G.F β g (x s) i)
      ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have he : HasDerivAt (fun s => Real.exp (κ * s)) (Real.exp (κ * s) * κ) s := by
        have := ((hasDerivAt_id s).const_mul κ).exp
        simpa [mul_comm] using this
      exact (he.mul (hder i s hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
      have hsum : 0 ≤ ∑ j, G.w i j * x s j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (hnn s hs0 j)
      have hgi := hlow i (x s i) (hx.2.2 s hs0 i)
      rw [F_apply]
      have hxi := hnn s hs0 i
      have : 0 ≤ κ * x s i + (-β * (G.deg i * x s i - ∑ j, G.w i j * x s j) + g i (x s i)) := by
        simp only [κ]; nlinarith
      have hpos := Real.exp_pos (κ * s)
      nlinarith
  have hzero : ∀ s ∈ Icc 0 t, x s i = 0 := by
    intro s hs
    have := hmono hs.1 (show (0 : ℝ) ≤ t from ht.le) hs.2
    simp only [hti, mul_zero] at this
    have hpos := Real.exp_pos (κ * s)
    have hxs := hnn s hs.1 i
    have : x s i ≤ 0 := by
      by_contra h; push Not at h
      have := mul_pos hpos h
      linarith
    linarith
  -- Step 2: the zero set spreads along positive-weight edges
  set P : n → Prop := fun j => ∀ s ∈ Ioo 0 t, x s j = 0
  have hstep : ∀ a b, P a → 0 < G.w a b → P b := by
    intro a b ha hab s hs
    have hd0 : HasDerivAt (fun s => x s a) 0 s := by
      have hev : (fun s => x s a) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using ha r hr
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    have hF : G.F β g (x s) a = 0 := (hder a s hs.1).unique hd0
    rw [F_apply, ha s hs, hg0, mul_zero, zero_sub, add_zero] at hF
    have hsum : ∑ j, G.w a j * x s j = 0 := by
      have : β * ∑ j, G.w a j * x s j = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hβ.ne'
      · exact h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (G.nonneg a j) (hnn s hs.1.le j))).1 hsum b (Finset.mem_univ _)
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h hab.ne'
    · exact h
  have hall : ∀ j, P j := by
    intro j
    induction hG i j with
    | refl => exact fun s hs => hzero s ⟨hs.1.le, hs.2.le⟩
    | tail _ hbc ih => exact hstep _ _ ih hbc
  -- Step 3: by continuity `x(0) = 0`, a contradiction
  apply hx0
  funext j
  have hlim : Tendsto (fun s => x s j) (𝓝[>] 0) (𝓝 (x 0 j)) :=
    ((hcomp j) 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hev : (fun s => x s j) =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with r hr using hall j r hr
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- Backward uniqueness on `[0, b]`: two solutions of `x' = F(x)` in `X` that agree at time `b`
agree at time `0` (`F` is Lipschitz on `X`; "two solutions that meet at time t coincide at all
earlier times", proof of Theorem II.9). -/
lemma back_unique (β : ℝ) {g : n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) {M b : ℝ}
    {f₁ f₂ : ℝ → n → ℝ}
    (h₁c : ContinuousOn f₁ (Icc 0 b)) (h₁d : ∀ t ∈ Ioc 0 b, HasDerivAt f₁ (G.F β g (f₁ t)) t)
    (h₁s : ∀ t ∈ Ioc 0 b, f₁ t ∈ box M)
    (h₂c : ContinuousOn f₂ (Icc 0 b)) (h₂d : ∀ t ∈ Ioc 0 b, HasDerivAt f₂ (G.F β g (f₂ t)) t)
    (h₂s : ∀ t ∈ Ioc 0 b, f₂ t ∈ box M) (hb : 0 ≤ b) (heq : f₁ b = f₂ b) : f₁ 0 = f₂ 0 := by
  obtain ⟨K, hK⟩ := G.F_lipschitz β hg M
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => G.F β g) (s := fun _ => box M)
    (fun _ _ => hK) h₁c (fun t ht => (h₁d t ht).hasDerivWithinAt) h₁s
    h₂c (fun t ht => (h₂d t ht).hasDerivWithinAt) h₂s heq ⟨le_rfl, hb⟩

omit [Fintype n] in
/-- A seed state `c e_s` (`n ≥ 2`) has a zero entry, so it is not entrywise positive. -/
lemma seed_not_pos [Nontrivial n] (c : ℝ) (s : n) (v : n → ℝ) (hv : ∀ j, 0 < v j) :
    c • e s ≠ v := by
  intro h
  obtain ⟨j, hj⟩ := exists_ne s
  have := congrFun h j
  simp [e, hj] at this
  exact (hv j).ne this

/-- One direction of the time comparison in Theorem II.9: `T < T'` is impossible. -/
lemma time_not_lt [Nontrivial n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β) {g : n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hg0 : ∀ i, g i 0 = 0) {M : ℝ} {x y : ℝ → n → ℝ}
    (hx : G.IsNonlinSol β g M x) (hy : G.IsNonlinSol β g M y) {c : ℝ} {s : n}
    (hx0 : x 0 = c • e s) (hy0 : y 0 ≠ 0) {T T' : ℝ} (hT : 0 ≤ T) (hTT : T < T')
    (h : x T = y T') : False := by
  set d := T' - T with hd
  have hd0 : 0 < d := by linarith
  -- `z(t) = y(t + d)` is a solution on `[0, T]` meeting `x` at time `T`
  have hz : x 0 = y (0 + d) := by
    refine G.back_unique β hg (M := M) (b := T) (f₂ := fun t => y (t + d))
      (hx.1.mono Icc_subset_Ici_self) (fun t ht => hx.2.1 t ht.1) (fun t ht => hx.2.2 t ht.1.le)
      ?_ ?_ ?_ hT ?_
    · exact hy.1.comp (continuousOn_id.add continuousOn_const) fun t ht => by
        simp only [mem_Ici]; linarith [ht.1]
    · intro t ht
      exact (hy.2.1 (t + d) (by linarith [ht.1])).comp_add_const t d
    · intro t ht
      exact hy.2.2 (t + d) (by linarith [ht.1])
    · simp only [hd]; rw [h]; ring_nf
  rw [zero_add, hx0] at hz
  exact seed_not_pos c s _ (fun j => G.lemma_II_9_1 hG hβ hg hg0 hy hy0 hd0 j) hz

/-- **Theorem II.9 (one snapshot, nonlinear).** On a connected network with `n ≥ 2`, `β > 0`,
`C¹` local reactions with `g_i(0) = 0`, if `Φ_T(c e_s) = Φ_{T'}(c' e_{s'})`, i.e. solutions
`x`, `y` in `X` with `x(0) = c e_s`, `y(0) = c' e_{s'}` satisfy `x(T) = y(T')`, then
`T = T'`, `c = c'` and `s = s'`. (Paper: `T, T' > 0`, `c, c' ∈ (0, M]`; the proof uses
`T, T' ≥ 0`, `c, c' ≠ 0`, and `c, c' ≤ M` is implied by `x(0), y(0) ∈ X`.) -/
theorem theorem_II_9 [Nontrivial n] (hG : G.Connected) {β : ℝ} (hβ : 0 < β)
    {g : n → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i)) (hg0 : ∀ i, g i 0 = 0) {M : ℝ}
    {x y : ℝ → n → ℝ} (hx : G.IsNonlinSol β g M x) (hy : G.IsNonlinSol β g M y)
    {c c' T T' : ℝ} {s s' : n} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hx0 : x 0 = c • e s) (hy0 : y 0 = c' • e s') (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (h : x T = y T') : T = T' ∧ c = c' ∧ s = s' := by
  have hne : ∀ (a : ℝ) (v : n), a ≠ 0 → a • e v ≠ 0 := by
    intro a v ha h0
    have := congrFun h0 v
    simp [e] at this
    exact ha this
  have hTT : T = T' := by
    rcases lt_trichotomy T T' with hlt | heq | hgt
    · exact (G.time_not_lt hG hβ hg hg0 hx hy hx0 (hy0 ▸ hne c' s' hc') hT hlt h).elim
    · exact heq
    · exact (G.time_not_lt hG hβ hg hg0 hy hx hy0 (hx0 ▸ hne c s hc) hT' hgt h.symm).elim
  subst hTT
  have h0 : x 0 = y 0 :=
    G.back_unique β hg (M := M) (b := T) (hx.1.mono Icc_subset_Ici_self)
      (fun t ht => hx.2.1 t ht.1) (fun t ht => hx.2.2 t ht.1.le)
      (hy.1.mono Icc_subset_Ici_self) (fun t ht => hy.2.1 t ht.1)
      (fun t ht => hy.2.2 t ht.1.le) hT h
  rw [hx0, hy0] at h0
  have hss : s = s' := by
    by_contra hne'
    have := congrFun h0 s
    simp [e, hne'] at this
    exact hc this
  subst hss
  have := congrFun h0 s
  simp [e] at this
  exact ⟨rfl, this, rfl⟩

end WGraph

end FTD.Paper2
