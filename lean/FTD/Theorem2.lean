/-
  Paper 1, Theorem 2 (arrival times, linearised model) and its proof (§4.4).

  Main result: `theorem2`.  Structure (following §4.4):
  * `Lam G = diag(δ) − W` (the paper's `Λ`); `linField_eq`: the linearised field is `αx − γΛx`.
  * `Lam_pow_eq_zero`, `Lam_pow_eq_lead`: `(Λ^n)_{ms} = 0` for `n < d(m)` and
    `(Λ^d)_{ms} = (−1)^d (W^d)_{ms}` for seeds `s` ("a product of `n` entries of `Λ` joining
    `s` to `m` must use at least `d` off-diagonal entries").
  * `key_estimate`: uniformly for `0 ≤ γt ≤ 1`,
    `|e^{−αt} u^lin_m(t) − (γt)^d W^χ_m/d!| ≤ C (γt)^{d+1}` with `C` independent of `γ`;
    this is the paper's `u^lin_m(t) = e^{αt}(γt)^d W^χ_m(1+O(γt))/d!`.
  * `hit_asymp`: the asymptotic expansion of the first hitting time from the key estimate.

  Formalisation choices:
  * Instead of identifying `u^lin(t)` with `e^{αt} e^{−γtΛ} χ` through Mathlib's matrix exponential
    and bounding the series tail, we compare `e^{−αt} u^lin(t)` directly with the Taylor polynomial
    `P_d(γt) = Σ_{n ≤ d} (−γt)^n Λ^n χ/n!` of `e^{−γtΛ}χ` (`Ppoly`): the difference solves
    `e' = −γΛe − γ (−γt)^d Λ^{d+1}χ/d!`, `e(0) = 0`, and Gronwall's inequality (Mathlib
    `norm_le_gronwallBound_of_norm_deriv_right_le`) bounds it by `C (γt)^{d+1}` for `γt ≤ 1`.
    This is the same estimate (the tail of the exponential series), proved without the series,
    and it needs no separate uniqueness theorem: it applies to every solution `ul γ`.
  * The hitting-time step: the paper characterises the first crossing via `G(t) = αt + d log t`.
    We prove the equivalent statement directly: for every `σ > 0` and `γ` small,
    `u^lin_m(t) < θ` for all `t ∈ [0, T₀ − σ]` and `u^lin_m(T₀ + σ) > θ`, where `T₀` is the
    right-hand side of Theorem 2; hence `T₀ − σ ≤ τ^lin_m ≤ T₀ + σ` (`hitTime` is an `sInf`).
    No continuity argument is needed, and the set is shown nonempty along the way.
  * Non-vacuity: `linSol_exists` shows `t ↦ e^{t(α − γΛ)} χ` (Mathlib matrix exponential) is a
    solution, so the hypothesis `hul` of `theorem2` can be met.
  * Only `θ > 0` is used (the theorem keeps the paper's `θ ∈ (0,1)`). No bound `u^lin ≤ 1` is
    used (none holds in general for the linear model).
  * Hypotheses: `m ∉ S` and `d(m) < ∞` (`hr`), exactly as in the paper; `d ≥ 1` and
    `W^χ_m > 0` are derived (`one_le_hop`, `chainSum_pos`).
-/
import FTD.Basics

open Real Filter Topology Set Matrix

namespace FTD.Net

variable {V : Type*} [Fintype V] [DecidableEq V]

section LinAlg
variable (G : Graph V)

/-- `Λ = diag(δ) − W` (paper §4.4). -/
noncomputable def Lam : Matrix V V ℝ := Matrix.diagonal G.deg - G.mat

lemma Lam_pow_succ_apply (n : ℕ) (i s : V) :
    (Lam G ^ (n + 1)) i s = G.deg i * (Lam G ^ n) i s - ∑ j, G.w i j * (Lam G ^ n) j s := by
  rw [pow_succ', Lam, sub_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_apply]
  rfl

lemma linField_eq (R : Reaction) (γ : ℝ) (x : V → ℝ) :
    linField G R γ x = R.α • x - γ • (Lam G *ᵥ x) := by
  funext i
  have h1 : (Lam G *ᵥ x) i = G.deg i * x i - ∑ j, G.w i j * x j := by
    rw [Lam, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; rfl
  simp only [linField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Graph.deg, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]
  ring

variable (S : Finset V)

lemma Lam_pow_eq_zero (n : ℕ) : ∀ i, (∀ k ≤ n, ¬ Reach G S k i) → ∀ s ∈ S, (Lam G ^ n) i s = 0 := by
  induction n with
  | zero =>
    intro i hi s hs
    have : i ≠ s := by
      rintro rfl; exact hi 0 le_rfl ((reach_zero_iff G S i).mpr hs)
    simp [this]
  | succ n ih =>
    intro i hi s hs
    rw [Lam_pow_succ_apply, ih i (fun k hk => hi k (by omega)) s hs, mul_zero, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases eq_or_lt_of_le (G.nonneg i j) with h0 | h0
    · rw [← h0, zero_mul]
    · rw [ih j (fun k hk hr => hi (k + 1) (by omega) ((reach_succ_iff G S k i).mpr ⟨j, h0, hr⟩)) s hs,
        mul_zero]

lemma Lam_pow_eq_lead (n : ℕ) : ∀ i, (∀ k < n, ¬ Reach G S k i) → ∀ s ∈ S,
    (Lam G ^ n) i s = (-1) ^ n * (G.mat ^ n) i s := by
  induction n with
  | zero => intro i _ s _; simp
  | succ n ih =>
    intro i hi s hs
    rw [Lam_pow_succ_apply, Lam_pow_eq_zero G S n i (fun k hk => hi k (by omega)) s hs, mul_zero,
      zero_sub, mat_pow_succ_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_lt_of_le (G.nonneg i j) with h0 | h0
    · rw [← h0]; ring
    · rw [ih j (fun k hk hr => hi (k + 1) (by omega) ((reach_succ_iff G S k i).mpr ⟨j, h0, hr⟩)) s hs]
      ring


/-- Taylor polynomial `P_N(s) = Σ_{n ≤ N} (−s)^n Λ^n χ / n!` of `e^{−sΛ} χ` (paper §4.4). -/
noncomputable def Ppoly (χ : V → ℝ) (N : ℕ) (s : ℝ) : V → ℝ :=
  ∑ n ∈ Finset.range (N + 1), ((-s) ^ n / (n.factorial : ℝ)) • (Lam G ^ n *ᵥ χ)

lemma hasDerivAt_negpow (N : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (-s) ^ (N + 1) / ((N + 1).factorial : ℝ))
      (-((-s) ^ N / (N.factorial : ℝ))) s := by
  have h := ((hasDerivAt_neg s).pow (N + 1)).div_const ((N + 1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma Ppoly_hasDerivAt (χ : V → ℝ) (N : ℕ) (s : ℝ) :
    HasDerivAt (Ppoly G χ N)
      (-(Lam G *ᵥ Ppoly G χ N s) + ((-s) ^ N / (N.factorial : ℝ)) • (Lam G ^ (N + 1) *ᵥ χ)) s := by
  induction N with
  | zero =>
    have : Ppoly G χ 0 = fun _ => χ := by
      funext s; simp [Ppoly]
    rw [this]
    convert hasDerivAt_const s χ using 1
    simp
  | succ N ih =>
    have : Ppoly G χ (N + 1) = fun s => Ppoly G χ N s +
        ((-s) ^ (N + 1) / ((N + 1).factorial : ℝ)) • (Lam G ^ (N + 1) *ᵥ χ) := by
      funext s; rw [Ppoly, Finset.sum_range_succ]; rfl
    rw [this]
    convert ih.add ((hasDerivAt_negpow N s).smul_const (Lam G ^ (N + 1) *ᵥ χ)) using 1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
    module


lemma Ppoly_zero (χ : V → ℝ) (N : ℕ) : Ppoly G χ N 0 = χ := by
  rw [Ppoly, Finset.sum_range_succ']
  simp

/-- A crude operator bound for `Λ` in the sup norm. -/
noncomputable def Kc : ℝ := ∑ i, ∑ j, |Lam G i j|

lemma Kc_nonneg : 0 ≤ Kc G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma norm_Lam_mulVec (x : V → ℝ) : ‖Lam G *ᵥ x‖ ≤ Kc G * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Kc_nonneg G) (norm_nonneg _))).2 fun i => ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j, Lam G i j * x j| ≤ ∑ j, |Lam G i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |Lam G i j| * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
          (abs_nonneg _)
    _ = (∑ j, |Lam G i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ Kc G * ‖x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |Lam G i j|)
          (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The `m`-entry of the Taylor polynomial of order `d = d(m)`: all terms of order `< d` vanish
and the order-`d` term is `s^d W^χ_m / d!` (paper §4.4). -/
lemma Ppoly_apply (Sd : Seeds V) (m : V) (s : ℝ) :
    Ppoly G Sd.χ (hop G Sd.S m) s m =
      s ^ hop G Sd.S m / ((hop G Sd.S m).factorial : ℝ) * chainSum G Sd.S Sd.χ (hop G Sd.S m) m := by
  set d := hop G Sd.S m with hd
  have hnr : ∀ k < d, ¬ Reach G Sd.S k m := fun k hk hr => absurd (hop_le G Sd.S hr) (by omega)
  -- restrict sums to the seeds
  have hS : ∀ n, (Lam G ^ n *ᵥ Sd.χ) m = ∑ j ∈ Sd.S, (Lam G ^ n) m j * Sd.χ j := by
    intro n
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    rw [Sd.zero j hj, mul_zero]
  rw [Ppoly, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hS, chainSum]
    have : ∑ j ∈ Sd.S, (Lam G ^ d) m j * Sd.χ j =
        (-1) ^ d * ∑ j ∈ Sd.S, Sd.χ j * (G.mat ^ d) m j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Lam_pow_eq_lead G Sd.S d m hnr j hj]; ring
    rw [this, neg_pow]
    have h1 : ((-1 : ℝ) ^ d * s ^ d) / (d.factorial : ℝ) * ((-1) ^ d * ∑ j ∈ Sd.S, Sd.χ j * (G.mat ^ d) m j)
        = ((-1) ^ d * (-1) ^ d) * (s ^ d / (d.factorial : ℝ) * ∑ j ∈ Sd.S, Sd.χ j * (G.mat ^ d) m j) := by
      ring
    rw [h1, ← mul_pow]; norm_num
  · intro n hn
    rw [Finset.mem_range] at hn
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hS, Finset.sum_eq_zero, mul_zero]
    intro j hj
    rw [Lam_pow_eq_zero G Sd.S n m (fun k hk => hnr k (by omega)) j hj, zero_mul]

lemma gronwall_aux {K ε x : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']; simp only [zero_mul, zero_add]
  have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
    have h2 := Real.add_one_le_exp (-(K * x))
    have h3 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (K * x)]
  calc ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK.le)
    _ = ε * x * Real.exp (K * x) := by field_simp


/-- The constant of the key estimate (independent of `γ`). -/
noncomputable def Cst (Sd : Seeds V) (d : ℕ) : ℝ :=
  ‖Lam G ^ (d + 1) *ᵥ Sd.χ‖ / (d.factorial : ℝ) * Real.exp (Kc G + 1)

lemma Cst_nonneg (Sd : Seeds V) (d : ℕ) : 0 ≤ Cst G Sd d :=
  mul_nonneg (div_nonneg (norm_nonneg _) (by positivity)) (Real.exp_pos _).le

/-- **Key estimate of §4.4.** Uniformly for `0 ≤ γt ≤ 1`,
`|e^{−αt} u^lin_m(t) − (γt)^d W^χ_m / d!| ≤ C (γt)^{d+1}` with `C` independent of `γ`
(equivalently `u^lin_m(t) = e^{αt}(γt)^d W^χ_m (1 + O(γt))/d!`). -/
theorem key_estimate (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ) {u : ℝ → V → ℝ}
    (hu : IsLinSol G R γ Sd.χ u) (m : V) {t : ℝ} (ht : 0 ≤ t) (hγt : γ * t ≤ 1) :
    |Real.exp (-R.α * t) * u t m - (γ * t) ^ hop G Sd.S m / ((hop G Sd.S m).factorial : ℝ) *
        chainSum G Sd.S Sd.χ (hop G Sd.S m) m| ≤ Cst G Sd (hop G Sd.S m) * (γ * t) ^ (hop G Sd.S m + 1) := by
  set d := hop G Sd.S m with hd
  set χ := Sd.χ
  set v : V → ℝ := Lam G ^ (d + 1) *ᵥ χ with hv
  set e : ℝ → V → ℝ := fun τ => Real.exp (-R.α * τ) • u τ - Ppoly G χ d (γ * τ) with he
  set e' : ℝ → V → ℝ := fun τ => -(γ • (Lam G *ᵥ e τ)) - (γ * ((-(γ * τ)) ^ d / (d.factorial : ℝ))) • v
    with he'
  have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt e (e' τ) (Ici 0) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => Real.exp (-R.α * τ)) (Real.exp (-R.α * τ) * (-R.α)) τ := by
      have := ((hasDerivAt_id τ).const_mul (-R.α)).exp
      simpa [mul_comm] using this
    have h2 := (h1.hasDerivWithinAt).smul (hu.2 τ hτ)
    have h3 : HasDerivAt (fun τ => Ppoly G χ d (γ * τ)) (γ • (-(Lam G *ᵥ Ppoly G χ d (γ * τ)) +
        ((-(γ * τ)) ^ d / (d.factorial : ℝ)) • v)) τ := by
      have hl : HasDerivAt (fun τ : ℝ => γ * τ) γ τ := by
        simpa using (hasDerivAt_id τ).const_mul γ
      exact (Ppoly_hasDerivAt G χ d (γ * τ)).scomp τ hl
    convert h2.sub h3.hasDerivWithinAt using 1
    rw [he', linField_eq]
    simp only [he]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    module
  have hcont : ContinuousOn e (Icc 0 t) := fun τ hτ =>
    ((hder τ hτ.1).continuousWithinAt).mono Icc_subset_Ici_self
  set M := ‖v‖
  set ε : ℝ := γ * ((γ * t) ^ d / (d.factorial : ℝ) * M) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hK : 0 < γ * (Kc G + 1) := mul_pos hγ (by linarith [Kc_nonneg G])
  have hbound : ∀ τ ∈ Ico 0 t, ‖e' τ‖ ≤ γ * (Kc G + 1) * ‖e τ‖ + ε := by
    intro τ hτ
    have hγτ : 0 ≤ γ * τ := mul_nonneg hγ.le hτ.1
    have hpow : |(-(γ * τ)) ^ d| ≤ (γ * t) ^ d := by
      rw [abs_pow, abs_neg, abs_of_nonneg hγτ]
      exact pow_le_pow_left₀ hγτ (mul_le_mul_of_nonneg_left hτ.2.le hγ.le) d
    calc ‖e' τ‖ ≤ ‖γ • (Lam G *ᵥ e τ)‖ + ‖(γ * ((-(γ * τ)) ^ d / (d.factorial : ℝ))) • v‖ := by
          rw [he']; exact (norm_sub_le _ _).trans (by rw [norm_neg])
      _ = γ * ‖Lam G *ᵥ e τ‖ + γ * (|(-(γ * τ)) ^ d| / (d.factorial : ℝ)) * M := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos hγ, Nat.abs_cast]
      _ ≤ γ * (Kc G * ‖e τ‖) + γ * ((γ * t) ^ d / (d.factorial : ℝ)) * M := by
          gcongr
          exact norm_Lam_mulVec G _
      _ ≤ γ * (Kc G + 1) * ‖e τ‖ + ε := by
          rw [hε]; nlinarith [norm_nonneg (e τ)]
  have he0 : ‖e 0‖ ≤ 0 := by
    simp [he, hu.1, Ppoly_zero, χ]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun τ hτ => (hder τ hτ.1).mono (Ici_subset_Ici.2 hτ.1)) he0 hbound t ⟨ht, le_rfl⟩
  rw [sub_zero] at hg
  have hg2 := hg.trans (gronwall_aux hK hε0)
  have hexp : Real.exp (γ * (Kc G + 1) * t) ≤ Real.exp (Kc G + 1) := by
    apply Real.exp_le_exp.2
    have : γ * (Kc G + 1) * t = (γ * t) * (Kc G + 1) := by ring
    rw [this]
    nlinarith [Kc_nonneg G]
  have hem : |e t m| ≤ ‖e t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e t) m
  have hetm : e t m = Real.exp (-R.α * t) * u t m -
      (γ * t) ^ d / (d.factorial : ℝ) * chainSum G Sd.S Sd.χ d m := by
    simp only [he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hd, Ppoly_apply]
  rw [← hetm]
  refine hem.trans (hg2.trans ?_)
  rw [Cst, hε, pow_succ]
  have hγt0 : 0 ≤ γ * t := mul_nonneg hγ.le ht
  have hA : 0 ≤ (γ * t) ^ d / (d.factorial : ℝ) * M := by positivity
  calc γ * ((γ * t) ^ d / (d.factorial : ℝ) * M) * t * Real.exp (γ * (Kc G + 1) * t)
      = ((γ * t) ^ d / (d.factorial : ℝ) * M) * (γ * t) * Real.exp (γ * (Kc G + 1) * t) := by ring
    _ ≤ ((γ * t) ^ d / (d.factorial : ℝ) * M) * (γ * t) * Real.exp (Kc G + 1) := by gcongr
    _ = M / (d.factorial : ℝ) * Real.exp (Kc G + 1) * ((γ * t) ^ d * (γ * t)) := by ring

end LinAlg

/-! ### The asymptotic expansion (end of §4.4) -/

section Asymptotics

/-- `T(L) = (d/α)L − (d/α) log L − (d/α) log(d/α) + (1/α) log(θ/B) + σ`;
with `σ = 0` and `L = log(1/γ)` this is the right-hand side of Theorem 2. -/
noncomputable def Tfun (α θ B : ℝ) (d : ℕ) (σ L : ℝ) : ℝ :=
  (d / α) * L - (d / α) * Real.log L - (d / α) * Real.log (d / α) + (1 / α) * Real.log (θ / B) + σ

variable {α θ B : ℝ} {d : ℕ}

lemma tendsto_log_div_self : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using this

lemma Tfun_ratio (hα : 0 < α) (hd : 1 ≤ d) (σ : ℝ) :
    Tendsto (fun L => Tfun α θ B d σ L / ((d / α) * L)) atTop (𝓝 1) := by
  have hdα : (0 : ℝ) < d / α := div_pos (by exact_mod_cast hd) hα
  set c := -(d / α) * Real.log (d / α) + (1 / α) * Real.log (θ / B) + σ
  have hlim : Tendsto (fun L : ℝ => 1 - Real.log L / L + (c / (d / α)) * L⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_div_self).add
      ((tendsto_const_nhds (x := c / (d / α))).mul tendsto_inv_atTop_zero)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [Tfun]
  simp only [c]
  field_simp
  ring

lemma Tfun_pos (hα : 0 < α) (hd : 1 ≤ d) (σ : ℝ) : ∀ᶠ L in atTop, 0 < Tfun α θ B d σ L := by
  have hdα : (0 : ℝ) < d / α := div_pos (by exact_mod_cast hd) hα
  filter_upwards [(Tfun_ratio (θ := θ) (B := B) hα hd σ).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with L h1 hL
  have hpos : 0 < (d / α) * L := mul_pos hdα hL
  have := (lt_div_iff₀ hpos).1 h1
  linarith

lemma Tfun_exp (hα : 0 < α) (hd : 1 ≤ d) (σ : ℝ) :
    Tendsto (fun L => Real.exp (-L) * Tfun α θ B d σ L) atTop (𝓝 0) := by
  have hdα : (0 : ℝ) < d / α := div_pos (by exact_mod_cast hd) hα
  have h1 : Tendsto (fun L : ℝ => L * Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have := (h1.mul_const (d / α)).mul (Tfun_ratio (θ := θ) (B := B) hα hd σ)
  rw [zero_mul, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  field_simp

lemma Tfun_phase (hα : 0 < α) (hd : 1 ≤ d) (σ : ℝ) :
    Tendsto (fun L => α * Tfun α θ B d σ L + d * Real.log (Tfun α θ B d σ L) - d * L) atTop
      (𝓝 (Real.log (θ / B) + α * σ)) := by
  have hdα : (0 : ℝ) < d / α := div_pos (by exact_mod_cast hd) hα
  have hlog : Tendsto (fun L => Real.log (Tfun α θ B d σ L / ((d / α) * L))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp (Tfun_ratio (θ := θ) (B := B) hα hd σ)
    rw [Real.log_one] at this
    exact this
  have := (tendsto_const_nhds (x := Real.log (θ / B) + α * σ)).add (hlog.const_mul (d : ℝ))
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, Tfun_pos (θ := θ) (B := B) hα hd σ] with L hL hT
  rw [Real.log_div hT.ne' (mul_pos hdα hL).ne', Real.log_mul hdα.ne' hL.ne']
  rw [Tfun]
  field_simp
  ring

lemma tendsto_Lg : Tendsto Lg (𝓝[>] (0 : ℝ)) atTop := by
  have := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine this.congr fun γ => ?_
  simp [Lg, one_div]

lemma exp_neg_Lg {γ : ℝ} (hγ : 0 < γ) : Real.exp (-Lg γ) = γ := by
  rw [Lg, one_div, Real.log_inv, neg_neg, Real.exp_log hγ]

lemma exp_mul_pow_eq {α γ T L : ℝ} (d : ℕ) (hγ : Real.exp (-L) = γ) (hT : 0 < T) :
    Real.exp (α * T) * (γ * T) ^ d = Real.exp (α * T + d * Real.log T - d * L) := by
  rw [← hγ, mul_pow, ← Real.exp_log hT, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.log_exp,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Asymptotics of the first hitting time from the key estimate (end of §4.4).
`u γ t` stands for `u^lin_m(t)` at coupling `γ`; the hypothesis is the key estimate. -/
theorem hit_asymp {C : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hB : 0 < B) (hC : 0 ≤ C) (hd : 1 ≤ d)
    (u : ℝ → ℝ → ℝ)
    (hu : ∀ γ, 0 < γ → ∀ t, 0 ≤ t → γ * t ≤ 1 →
      |Real.exp (-α * t) * u γ t - (γ * t) ^ d * B| ≤ C * (γ * t) ^ (d + 1)) :
    Tendsto (fun γ => sInf {t : ℝ | 0 ≤ t ∧ θ ≤ u γ t} - Tfun α θ B d 0 (Lg γ)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set σ := ε / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  -- the two comparison times `T± = T₀ ± σ`
  set Tp : ℝ → ℝ := fun γ => Tfun α θ B d σ (Lg γ) with hTp
  set Tm : ℝ → ℝ := fun γ => Tfun α θ B d (-σ) (Lg γ) with hTm
  have hγT : ∀ σ', Tendsto (fun γ => γ * Tfun α θ B d σ' (Lg γ)) (𝓝[>] 0) (𝓝 0) := by
    intro σ'
    refine ((Tfun_exp (θ := θ) (B := B) hα hd σ').comp tendsto_Lg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    simp only [Function.comp, exp_neg_Lg hγ]
  have hpos : ∀ σ', ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < Tfun α θ B d σ' (Lg γ) := fun σ' =>
    tendsto_Lg.eventually (Tfun_pos hα hd σ')
  have hph : ∀ σ', Tendsto (fun γ => Real.exp (α * Tfun α θ B d σ' (Lg γ)) *
      (γ * Tfun α θ B d σ' (Lg γ)) ^ d) (𝓝[>] 0) (𝓝 (θ / B * Real.exp (α * σ'))) := by
    intro σ'
    have := (Real.continuous_exp.tendsto _).comp
      ((Tfun_phase (θ := θ) (B := B) hα hd σ').comp tendsto_Lg)
    rw [Real.exp_add, Real.exp_log (div_pos hθ hB)] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hpos σ'] with γ hγ hT
    simp only [Function.comp]
    rw [exp_mul_pow_eq d (exp_neg_Lg hγ) hT]
  -- upper comparison: `F₊ → θ e^{ασ} > θ`
  have hFp : Tendsto (fun γ => (Real.exp (α * Tp γ) * (γ * Tp γ) ^ d) * (B - C * (γ * Tp γ)))
      (𝓝[>] 0) (𝓝 (θ / B * Real.exp (α * σ) * (B - C * 0))) :=
    (hph σ).mul (tendsto_const_nhds.sub ((hγT σ).const_mul C))
  have hFm : Tendsto (fun γ => (Real.exp (α * Tm γ) * (γ * Tm γ) ^ d) * (B + C * (γ * Tm γ)))
      (𝓝[>] 0) (𝓝 (θ / B * Real.exp (α * -σ) * (B + C * 0))) :=
    (hph (-σ)).mul (tendsto_const_nhds.add ((hγT (-σ)).const_mul C))
  have hvp : θ < θ / B * Real.exp (α * σ) * (B - C * 0) := by
    have e1 : θ / B * Real.exp (α * σ) * (B - C * 0) = θ * Real.exp (α * σ) := by
      rw [mul_zero, sub_zero]; field_simp
    rw [e1]
    have : 1 < Real.exp (α * σ) := Real.one_lt_exp_iff.2 (mul_pos hα hσ0)
    nlinarith
  have hvm : θ / B * Real.exp (α * -σ) * (B + C * 0) < θ := by
    have e1 : θ / B * Real.exp (α * -σ) * (B + C * 0) = θ * Real.exp (α * -σ) := by
      rw [mul_zero, add_zero]; field_simp
    rw [e1]
    have : Real.exp (α * -σ) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    nlinarith
  filter_upwards [self_mem_nhdsWithin, hFp.eventually (lt_mem_nhds hvp),
    hFm.eventually (gt_mem_nhds hvm), hpos σ, hpos (-σ),
    (hγT σ).eventually (gt_mem_nhds one_pos), (hγT (-σ)).eventually (gt_mem_nhds one_pos)]
    with γ hγ hFp' hFm' hTp0 hTm0 hγTp hγTm
  have hγ : 0 < γ := hγ
  change θ < _ at hFp'
  change _ < θ at hFm'
  set A := {t : ℝ | 0 ≤ t ∧ θ ≤ u γ t}
  -- `T₊ ∈ A`
  have hmem : Tp γ ∈ A := by
    refine ⟨hTp0.le, ?_⟩
    have h := hu γ hγ (Tp γ) hTp0.le hγTp.le
    have hl := (abs_le.1 h).1
    have hγt : 0 ≤ γ * Tp γ := mul_nonneg hγ.le hTp0.le
    have heq : u γ (Tp γ) = Real.exp (α * Tp γ) * (Real.exp (-α * Tp γ) * u γ (Tp γ)) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [heq]
    refine hFp'.le.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [pow_succ] at hl
    nlinarith
  -- every `t ∈ A` is `> T₋`
  have hlow : ∀ t ∈ A, Tm γ < t := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hγt : 0 ≤ γ * t := mul_nonneg hγ.le ht.1
    have hγtT : γ * t ≤ γ * Tm γ := mul_le_mul_of_nonneg_left hcon hγ.le
    have h := hu γ hγ t ht.1 (hγtT.trans hγTm.le)
    have hr := (abs_le.1 h).2
    have heq : u γ t = Real.exp (α * t) * (Real.exp (-α * t) * u γ t) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h1 : u γ t ≤ Real.exp (α * t) * ((γ * t) ^ d * (B + C * (γ * t))) := by
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [pow_succ] at hr
      nlinarith
    have h2 : Real.exp (α * t) * ((γ * t) ^ d * (B + C * (γ * t))) ≤
        Real.exp (α * Tm γ) * (γ * Tm γ) ^ d * (B + C * (γ * Tm γ)) := by
      rw [← mul_assoc]
      have hBC : 0 ≤ B + C * (γ * t) := by positivity
      gcongr
    linarith [ht.2]
  have hne : A.Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
  have hup : sInf A ≤ Tp γ := csInf_le hbdd hmem
  have hlo : Tm γ ≤ sInf A := le_csInf hne fun t ht => (hlow t ht).le
  have hTp' : Tp γ = Tfun α θ B d 0 (Lg γ) + σ := by simp only [hTp, Tfun]; ring
  have hTm' : Tm γ = Tfun α θ B d 0 (Lg γ) - σ := by simp only [hTm, Tfun]; ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end Asymptotics

/-! ### Non-vacuity: the linearised model has solutions -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
lemma matExp_hasDerivAt (A : Matrix V V ℝ) (χ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ χ) (A *ᵥ (NormedSpace.exp (t • A) *ᵥ χ)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  let L : Matrix V V ℝ →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun M => M *ᵥ χ
      map_add' := fun M N => Matrix.add_mulVec M N χ
      map_smul' := fun c M => Matrix.smul_mulVec c M χ }
  have hL := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h
  rw [Matrix.mulVec_mulVec]
  exact hL

/-- **Non-vacuity of Theorem 2.** For every `γ`, the linearised model has a solution on `[0,∞)`:
`u^lin(t) = e^{t(α − γΛ)} χ` (paper §4.4: `u^lin(t) = e^{αt} e^{−γtΛ} u(0)`). -/
theorem linSol_exists (G : Graph V) (R : Reaction) (γ : ℝ) (χ : V → ℝ) :
    IsLinSol G R γ χ (fun t => NormedSpace.exp (t • (R.α • (1 : Matrix V V ℝ) - γ • Lam G)) *ᵥ χ) := by
  refine ⟨by simp, fun t _ => ?_⟩
  have h := matExp_hasDerivAt (R.α • (1 : Matrix V V ℝ) - γ • Lam G) χ t
  rw [linField_eq]
  convert h.hasDerivWithinAt using 1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-! ### Theorem 2 -/

/-- **Theorem 2 (arrival times, linearised model).** Let `u^lin` solve (1) with `f(u)` replaced
by `αu` and initial value `χ`, and let `τ^lin_m` be its first hitting time of `θ`. For `m ∉ S` with
`d = d(m) < ∞`, as `γ → 0⁺`,
`τ^lin_m = (d/α)L − (d/α) log L − (d/α) log(d/α) + (1/α) log(θ d!/W^χ_m) + o(1)`,
`L = log(1/γ)`, `W^χ_m = Σ_s χ_s (W^d)_{ms}`. -/
theorem theorem2 (G : Graph V) (R : Reaction) (Sd : Seeds V) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (ul : ℝ → ℝ → V → ℝ) (hul : ∀ γ, 0 < γ → IsLinSol G R γ Sd.χ (ul γ))
    {m : V} (hm : m ∉ Sd.S) (hr : ∃ k, Reach G Sd.S k m) :
    Tendsto (fun γ => hitTime θ (ul γ) m
        - thm2RHS R θ (chainSum G Sd.S Sd.χ (hop G Sd.S m) m) (hop G Sd.S m) γ)
      (𝓝[>] 0) (𝓝 0) := by
  set d := hop G Sd.S m with hd
  set W := chainSum G Sd.S Sd.χ d m with hW
  have hWpos : 0 < W := chainSum_pos G Sd.S Sd.pos hr
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  set B := W / (d.factorial : ℝ) with hB
  have hBpos : 0 < B := div_pos hWpos hfac
  have hd1 : 1 ≤ d := one_le_hop G Sd.S hm hr
  have h := hit_asymp (α := R.α) (θ := θ) (B := B) (d := d) (C := Cst G Sd d) R.α_pos hθ.1 hBpos
    (Cst_nonneg G Sd d) hd1 (fun γ t => ul γ t m) (fun γ hγ t ht hγt => by
      have := key_estimate G R Sd hγ (hul γ hγ) m ht hγt
      rw [← hd, ← hW] at this
      convert this using 3
      rw [hB]; ring)
  refine h.congr fun γ => ?_
  congr 1
  rw [thm2RHS, Tfun, hB, div_div_eq_mul_div, add_zero]

end FTD.Net
