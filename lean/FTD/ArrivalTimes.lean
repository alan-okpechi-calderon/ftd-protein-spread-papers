/-
  Paper 1 ("Arrival times of misfolded-protein spread on brain networks"):
  * Lemma 1 (exact Duhamel identity),
  * the constant identity behind Corollary 3: −log c_d + d log d − log d! = log d,
  * Corollary 3 derived from Theorems 1 and 2 (taken as hypotheses), including the
    divergence of the gap,
  * Proposition 4, first part: q_k is constant on [k−1, ∞).
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

open Real Filter Topology MeasureTheory intervalIntegral

namespace FTD.Arrival

/-! ### Lemma 1 -/

/-- **Lemma 1 (exact Duhamel identity).** Let `u : V → ℝ → ℝ` solve
`u_i' = γ Σ_j w_ij u_j − γ δ_i u_i + f(u_i)`, with `f` continuous, and put
`g(u) = f(u) − α u`, `E_i = e^{−αt} u_i`, `Z_j(t) = ∫₀ᵗ e^{−αr} u_j(r) dr`,
`a_i = γ Σ_j w_ij Z_j`. Then
`E_i(t) = E_i(0) + a_i(t) − γ δ_i Z_i(t) + ∫₀ᵗ e^{−αr} g(u_i(r)) dr`. -/
theorem lemma1 {V : Type*} [Fintype V] (w : V → V → ℝ) (δ : V → ℝ) (γ α : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (u : V → ℝ → ℝ) (hu : ∀ j, Continuous (u j))
    (hode : ∀ i t, HasDerivAt (u i)
      (γ * ∑ j, w i j * u j t - γ * δ i * u i t + f (u i t)) t)
    (i : V) (t : ℝ) :
    exp (-α * t) * u i t =
      exp (-α * 0) * u i 0
      + γ * ∑ j, w i j * (∫ r in (0 : ℝ)..t, exp (-α * r) * u j r)
      - γ * δ i * (∫ r in (0 : ℝ)..t, exp (-α * r) * u i r)
      + ∫ r in (0 : ℝ)..t, exp (-α * r) * (f (u i r) - α * u i r) := by
  -- derivative of E_i
  have hE : ∀ x, HasDerivAt (fun r => exp (-α * r) * u i r)
      (exp (-α * x) * (γ * ∑ j, w i j * u j x) - γ * δ i * (exp (-α * x) * u i x)
        + exp (-α * x) * (f (u i x) - α * u i x)) x := by
    intro x
    have h1 : HasDerivAt (fun r => exp (-α * r)) (exp (-α * x) * (-α)) x := by
      have := ((hasDerivAt_id x).const_mul (-α)).exp
      simpa [mul_comm] using this
    convert h1.mul (hode i x) using 1
    ring
  have hcont : ∀ j, Continuous fun r => exp (-α * r) * u j r := fun j =>
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul (hu j)
  have hcontg : Continuous fun r => exp (-α * r) * (f (u i r) - α * u i r) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hf.comp (hu i)).sub (continuous_const.mul (hu i)))
  have hsumc : Continuous fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hu j)))
  have hint := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun x _ => hE x)
    (((hsumc.sub (continuous_const.mul (hcont i))).add hcontg).intervalIntegrable 0 t)
  have hsplit :
      (∫ r in (0 : ℝ)..t, (exp (-α * r) * (γ * ∑ j, w i j * u j r)
          - γ * δ i * (exp (-α * r) * u i r) + exp (-α * r) * (f (u i r) - α * u i r)))
        = γ * ∑ j, w i j * (∫ r in (0 : ℝ)..t, exp (-α * r) * u j r)
          - γ * δ i * (∫ r in (0 : ℝ)..t, exp (-α * r) * u i r)
          + ∫ r in (0 : ℝ)..t, exp (-α * r) * (f (u i r) - α * u i r) := by
    have hA : IntervalIntegrable (fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r)
        - γ * δ i * (exp (-α * r) * u i r)) volume 0 t :=
      (hsumc.sub (continuous_const.mul (hcont i))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add (f := fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r)
        - γ * δ i * (exp (-α * r) * u i r))
        (g := fun r => exp (-α * r) * (f (u i r) - α * u i r)) hA
        (hcontg.intervalIntegrable 0 t)]
    rw [intervalIntegral.integral_sub (f := fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r))
        (g := fun r => γ * δ i * (exp (-α * r) * u i r)) (hsumc.intervalIntegrable 0 t)
        ((continuous_const.mul (hcont i)).intervalIntegrable 0 t)]
    rw [intervalIntegral.integral_const_mul (γ * δ i) (fun r => exp (-α * r) * u i r)]
    have : (fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r))
        = fun r => γ * ∑ j, w i j * (exp (-α * r) * u j r) := by
      funext r; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuous_const.mul (hcont j)).intervalIntegrable 0 t
  rw [hsplit] at hint
  linarith

/-! ### The constant `c_d` and Corollary 3 -/

/-- `c_d = d^{d−2}/(d−1)!`. -/
noncomputable def c (d : ℕ) : ℝ := (d : ℝ) ^ ((d : ℤ) - 2) / ((d - 1).factorial : ℝ)

lemma c_eq {d : ℕ} (hd : 1 ≤ d) : c d = (d : ℝ) ^ d / ((d : ℝ) * (d.factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hz : ((m : ℝ) + 1) ^ (((m + 1 : ℕ) : ℤ) - 2)
      = ((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    rw [zpow_sub₀ hpos.ne', zpow_natCast, zpow_ofNat]
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  simp only [c, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hz' : ((m : ℝ) + 1) ^ ((m : ℤ) + 1 - 2)
      = ((m : ℝ) + 1) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    rw [← hz]; push_cast; rfl
  rw [hz']
  field_simp

lemma c_pos {d : ℕ} (hd : 1 ≤ d) : 0 < c d := by
  rw [c_eq hd]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  positivity

/-- The identity used in the proof of Corollary 3: `−log c_d + d log d − log d! = log d`. -/
theorem log_c_identity {d : ℕ} (hd : 1 ≤ d) :
    -Real.log (c d) + d * Real.log d - Real.log (d.factorial) = Real.log d := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [c_eq hd, Real.log_div (by positivity) (by positivity), Real.log_mul h0.ne' hf.ne',
    Real.log_pow]
  ring

/-- `L(γ) = log(1/γ)`. -/
noncomputable def Lg (γ : ℝ) : ℝ := Real.log (1 / γ)

lemma tendsto_Lg : Tendsto Lg (𝓝[>] 0) atTop := by
  have : Lg = fun γ => Real.log (γ⁻¹) := by funext γ; simp [Lg]
  rw [this]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Right-hand side of Theorem 1 (nonlinear model). -/
noncomputable def thm1RHS (α hθ W : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (d / α) * Lg γ - ((d - 1) / α) * Real.log (Lg γ) - (1 / α) * Real.log W + hθ
    + ((d - 1) / α) * Real.log α - (1 / α) * Real.log (c d)

/-- Right-hand side of Theorem 2 (linearised model). -/
noncomputable def thm2RHS (α θ Wχ : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (d / α) * Lg γ - (d / α) * Real.log (Lg γ) - (d / α) * Real.log (d / α)
    + (1 / α) * Real.log (θ * d.factorial / Wχ)

/-- Right-hand side of Corollary 3. -/
noncomputable def cor3RHS (α κθ W Wχ : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (1 / α) * Real.log (d * Lg γ / α) + κθ + (1 / α) * Real.log (Wχ / W)

lemma rhs_identity {α θ hθ κθ W Wχ : ℝ} {d : ℕ} (hα : 0 < α) (hθ0 : 0 < θ) (hW : 0 < W)
    (hWχ : 0 < Wχ) (hd : 1 ≤ d) (hκ : hθ - (1 / α) * Real.log θ = κθ) {γ : ℝ}
    (hL : 0 < Lg γ) :
    thm1RHS α hθ W d γ - thm2RHS α θ Wχ d γ = cor3RHS α κθ W Wχ d γ := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hid := log_c_identity hd
  simp only [thm1RHS, thm2RHS, cor3RHS]
  rw [Real.log_div (x := (d : ℝ) * Lg γ) (by positivity) hα.ne', Real.log_mul h0.ne' hL.ne',
    Real.log_div (x := (d : ℝ)) h0.ne' hα.ne', Real.log_div (by positivity) hWχ.ne',
    Real.log_mul hθ0.ne' hf.ne', Real.log_div hWχ.ne' hW.ne', ← hκ]
  have hlc : Real.log (c d) = d * Real.log d - Real.log (d.factorial) - Real.log d := by
    linarith
  rw [hlc]
  field_simp
  ring

/-- **Corollary 3 from Theorems 1 and 2.** If `τ_m − (Theorem 1 RHS) → 0` and
`τ^lin_m − (Theorem 2 RHS) → 0` as `γ → 0⁺`, with `κ(θ) = h(θ) − (1/α) log θ`, then
`τ_m − τ^lin_m − [(1/α) log(dL/α) + κ(θ) + (1/α) log(W^χ_m/𝒲_m)] → 0`, and the gap
`τ_m − τ^lin_m` tends to `+∞`. -/
theorem corollary3 {α θ hθ κθ W Wχ : ℝ} {d : ℕ} (hα : 0 < α) (hθ0 : 0 < θ) (hW : 0 < W)
    (hWχ : 0 < Wχ) (hd : 1 ≤ d) (hκ : hθ - (1 / α) * Real.log θ = κθ)
    (τ τlin : ℝ → ℝ)
    (h1 : Tendsto (fun γ => τ γ - thm1RHS α hθ W d γ) (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun γ => τlin γ - thm2RHS α θ Wχ d γ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun γ => τ γ - τlin γ - cor3RHS α κθ W Wχ d γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ => τ γ - τlin γ) (𝓝[>] 0) atTop := by
  have hLpos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < Lg γ :=
    tendsto_Lg.eventually (eventually_gt_atTop 0)
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  have heq : (fun γ => τ γ - thm1RHS α hθ W d γ - (τlin γ - thm2RHS α θ Wχ d γ))
      =ᶠ[𝓝[>] 0] fun γ => τ γ - τlin γ - cor3RHS α κθ W Wχ d γ := by
    filter_upwards [hLpos] with γ hγ
    rw [← rhs_identity hα hθ0 hW hWχ hd hκ hγ]; ring
  have hA := hsub.congr' heq
  refine ⟨hA, ?_⟩
  -- the comparison term tends to +∞ because log(dL/α) → ∞
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : Tendsto (fun γ => cor3RHS α κθ W Wχ d γ) (𝓝[>] 0) atTop := by
    have hlin : Tendsto (fun γ => d * Lg γ / α) (𝓝[>] 0) atTop := by
      have := (tendsto_Lg.const_mul_atTop h0).atTop_div_const hα
      simpa using this
    have hlog := Real.tendsto_log_atTop.comp hlin
    have := (hlog.const_mul_atTop (one_div_pos.mpr hα)).atTop_add
      (tendsto_const_nhds (x := κθ + (1 / α) * Real.log (Wχ / W)))
    refine this.congr fun γ => ?_
    simp only [cor3RHS, Function.comp]; ring
  have := hR.atTop_add hA
  refine this.congr fun γ => ?_
  ring

/-! ### Proposition 4, first part -/

/-- `q₁ ≡ 1`, `q_{k+1}(σ) = ∫₀^{min(σ,k)} q_k`. (Index shifted: `q 0` is `q₁`.) -/
noncomputable def q : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun σ => ∫ r in (0 : ℝ)..min σ (k + 1), q k r

/-- **Proposition 4 (first part).** `q_{k}` is constant on `[k−1, ∞)`: in the shifted
indexing, `q (k+1)` is constant on `[k+1, ∞)`, with value `q (k+1) (k+1)`. -/
theorem q_const (k : ℕ) {σ : ℝ} (hσ : (k : ℝ) + 1 ≤ σ) :
    q (k + 1) σ = q (k + 1) ((k : ℝ) + 1) := by
  simp only [q, min_eq_right hσ, min_self]

/-- `q₁` is constant everywhere (the case `k = 1`). -/
theorem q_zero_const (σ : ℝ) : q 0 σ = 1 := rfl

/-- `c₂ = 1`: `q₂(1) = 1`. -/
theorem q_one_val : q 1 1 = 1 := by
  simp [q]

end FTD.Arrival

namespace FTD.Arrival

open Real Filter Topology MeasureTheory intervalIntegral Set

/-- Lemma 1 with the solution only assumed on `[0, t]` (continuous there, differentiable
on the open interval), as in the paper (solutions for `t ≥ 0`). -/
theorem lemma1' {V : Type*} [Fintype V] (w : V → V → ℝ) (δ : V → ℝ) (γ α : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (u : V → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ j, ContinuousOn (u j) (Icc 0 t))
    (hode : ∀ i, ∀ x ∈ Ioo 0 t, HasDerivAt (u i)
      (γ * ∑ j, w i j * u j x - γ * δ i * u i x + f (u i x)) x)
    (i : V) :
    exp (-α * t) * u i t =
      exp (-α * 0) * u i 0
      + γ * ∑ j, w i j * (∫ r in (0 : ℝ)..t, exp (-α * r) * u j r)
      - γ * δ i * (∫ r in (0 : ℝ)..t, exp (-α * r) * u i r)
      + ∫ r in (0 : ℝ)..t, exp (-α * r) * (f (u i r) - α * u i r) := by
  have hE : ∀ x ∈ Ioo 0 t, HasDerivAt (fun r => exp (-α * r) * u i r)
      (exp (-α * x) * (γ * ∑ j, w i j * u j x) - γ * δ i * (exp (-α * x) * u i x)
        + exp (-α * x) * (f (u i x) - α * u i x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun r => exp (-α * r)) (exp (-α * x) * (-α)) x := by
      have := ((hasDerivAt_id x).const_mul (-α)).exp
      simpa [mul_comm] using this
    convert h1.mul (hode i x hx) using 1
    ring
  have hexp : Continuous fun r : ℝ => exp (-α * r) :=
    continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont : ∀ j, ContinuousOn (fun r => exp (-α * r) * u j r) (Icc 0 t) := fun j =>
    hexp.continuousOn.mul (hu j)
  have hcontg : ContinuousOn (fun r => exp (-α * r) * (f (u i r) - α * u i r)) (Icc 0 t) :=
    hexp.continuousOn.mul ((hf.comp_continuousOn (hu i)).sub (continuousOn_const.mul (hu i)))
  have hsumc : ContinuousOn (fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r)) (Icc 0 t) :=
    hexp.continuousOn.mul (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hu j)))
  have ii : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) → IntervalIntegrable g volume 0 t :=
    fun hg => (hg.mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint := integral_eq_sub_of_hasDerivAt_of_le ht (hcont i) hE
    (ii ((hsumc.sub (continuousOn_const.mul (hcont i))).add hcontg))
  have hsplit :
      (∫ r in (0 : ℝ)..t, (exp (-α * r) * (γ * ∑ j, w i j * u j r)
          - γ * δ i * (exp (-α * r) * u i r) + exp (-α * r) * (f (u i r) - α * u i r)))
        = γ * ∑ j, w i j * (∫ r in (0 : ℝ)..t, exp (-α * r) * u j r)
          - γ * δ i * (∫ r in (0 : ℝ)..t, exp (-α * r) * u i r)
          + ∫ r in (0 : ℝ)..t, exp (-α * r) * (f (u i r) - α * u i r) := by
    rw [intervalIntegral.integral_add (f := fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r)
        - γ * δ i * (exp (-α * r) * u i r))
        (g := fun r => exp (-α * r) * (f (u i r) - α * u i r))
        (ii (hsumc.sub (continuousOn_const.mul (hcont i)))) (ii hcontg)]
    rw [intervalIntegral.integral_sub (f := fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r))
        (g := fun r => γ * δ i * (exp (-α * r) * u i r)) (ii hsumc)
        (ii (continuousOn_const.mul (hcont i)))]
    rw [intervalIntegral.integral_const_mul (γ * δ i) (fun r => exp (-α * r) * u i r)]
    have : (fun r => exp (-α * r) * (γ * ∑ j, w i j * u j r))
        = fun r => γ * ∑ j, w i j * (exp (-α * r) * u j r) := by
      funext r; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact ii (continuousOn_const.mul (hcont j))
  rw [hsplit] at hint
  linarith


end FTD.Arrival
