/-
  Paper 1, §4.3: proof of Theorem 1 (arrival times, nonlinear model), its last claim
  (regions with `d(m) = ∞` stay at `0`), and Corollary 3 as the difference of Theorems 1 and 2.
  Work package W4.

  The statements are exactly those of the paper (with the conventions of `FTD/Model.lean`):
  `hitTime θ (u γ) m` is `τ_m`, `thm1RHS` is the right-hand side of Theorem 1 without `o(1)`,
  and `o(1)` as `γ → 0⁺` is `Tendsto … (𝓝[>] 0) (𝓝 0)`.  No hypothesis beyond the paper's
  standing assumptions ((H), admissible seeds, `θ ∈ (0,1)`) is used.

  Formalisation choices: the constant `K` of §2 is any `K ≥ α` with `|f(u) − αu| ≤ Ku²` on
  `[0,1]` (obtained from `exists_K`); `D` is the maximum hop distance over reachable regions
  (`Dmax`).  The §4.2 induction is in `FTD/Induction.lean` (see its header).
-/
import FTD.Induction

open Real Filter Topology MeasureTheory Set

namespace FTD.Net

open FTD.Net.Ind FTD.Net.LP

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "qq" => FTD.Arrival.q

open Classical in
/-- `D := max{d(i) : d(i) < ∞}`. -/
noncomputable def Dmax (G : Graph V) (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun i => ∃ k, Reach G S k i)).sup (hop G S)

lemma hop_le_Dmax (G : Graph V) (S : Finset V) {i : V} (h : ∃ k, Reach G S k i) :
    hop G S i ≤ Dmax G S := by
  classical
  unfold Dmax
  exact Finset.le_sup (f := hop G S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The algebra at the end of §4.3: `h(θ) − (1/α) log N_m − (1/α) log c_k` is the right-hand
side of Theorem 1. -/
lemma rhs_alg (R : Reaction) (θ : ℝ) {γ W : ℝ} {k : ℕ} (hk : 1 ≤ k) (hγ : 0 < γ)
    (hL : 0 < Lg γ) (hW : 0 < W) :
    hfun R θ - (1 / R.α) * Real.log (Nsc R.α γ W k) - (1 / R.α) * Real.log (cconst k) =
      thm1RHS R θ W k γ := by
  have hα := R.α_pos'
  have hlogγ : Real.log γ = -Lg γ := by
    have h := FTD.Net.exp_neg_Lg hγ
    calc Real.log γ = Real.log (exp (-Lg γ)) := by rw [h]
      _ = -Lg γ := Real.log_exp _
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  unfold Nsc thm1RHS
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div hL.ne' hα.ne', hlogγ, hcast]
  field_simp
  ring

/-- **Theorem 1** (arrival times, nonlinear model). -/
theorem theorem1 (G : Graph V) (R : Reaction) (Sd : Seeds V) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (U : V → ℝ → ℝ) (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (u : ℝ → ℝ → V → ℝ) (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    {m : V} (hm : m ∉ Sd.S) (hr : ∃ k, Reach G Sd.S k m) :
    Tendsto (fun γ => hitTime θ (u γ) m
        - thm1RHS R θ (chainSum G Sd.S (fun s => amp R (U s)) (hop G Sd.S m) m) (hop G Sd.S m) γ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hKα, hg⟩ := exists_K R
  have hα := R.α_pos'
  have hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ Dmax G Sd.S :=
    fun i hi => hop_le_Dmax G Sd.S hi
  set k := hop G Sd.S m with hkdef
  have hk : 1 ≤ k := one_le_hop G Sd.S hm hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set W := chainSum G Sd.S (fun s => amp R (U s)) k m with hWdef
  have hWt : Wt G R Sd U m = W := rfl
  have hW : 0 < W := Wt_pos hU hr
  have hDC := DC_of (D := Dmax G Sd.S) hU hu hKα hg hD hr hk
  rw [← hkdef, hWt] at hDC
  have hE := (E_conv hu hKα hg hD hk hr rfl hW hDC).1
  have hc := cθ_pos R hθ
  have hck := cconst_pos hk
  have hK0 : 0 ≤ K := hα.le.trans hKα
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- continuity of `log` at `c_k`
  obtain ⟨δ, hδ, hlog⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log hck.ne')
    (R.α * ε / 3) (by positivity)
  set ε0 := min (δ / 2) (1 / 2) with hε0
  have hε00 : 0 < ε0 := lt_min (by positivity) (by norm_num)
  have h1 := ev_of_L (ev_poly_expL (2 * G.deg m / cθ R θ ^ 2) 1 one_pos (by positivity :
    (0 : ℝ) < ε / 3))
  have h2 := ev_of_L (ev_inv_sqrt (K / (R.α * cθ R θ)) (by positivity : (0 : ℝ) < ε / 3))
  have h3 := ev_of_L (ev_inv_sqrt 1 hθ.1)
  have h4 := ev_of_L (ev_poly_expL (G.deg m) 0 one_pos (by positivity : (0 : ℝ) < cθ R θ / 2))
  filter_upwards [ev_pos, Lg_pos_ev, bracket hu hKα hg hD hk hr rfl hW hDC (1 / 2) (by norm_num)
    le_rfl, hE ε0 hε00, h1, h2, h3, h4] with γ hγ hL hbr hEc h1 h2 h3 h4
  have hL0 : (0 : ℝ) < Lg γ := by linarith
  rw [← gamma_eq hγ] at h1 h4
  simp only [pow_zero, mul_one, pow_one] at h1 h4
  set L := Lg γ with hLdef
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqL : Real.sqrt L ≤ 1 + L := by
    have := Real.sqrt_le_self_iff.2 (Or.inr hL); linarith
  set η := etag γ with hηdef
  have hη0 : 0 < η := by rw [hηdef, etag]; positivity
  have hηθ : η < θ := by rw [hηdef, etag]; exact h3
  set s := firstTime η (u γ) m with hsdef
  set N := Nsc R.α γ W k with hNdef
  have hN : 0 < N := Nsc_pos k hα hγ hW hL0
  have hsol := hu γ hγ
  obtain ⟨hs1, -, r0, hr0, hr0η⟩ := hbr
  have hs0 : 0 ≤ s := le_trans (div_nonneg (mul_nonneg (by linarith) hL0.le) hα.le) hs1
  -- Lemma 6 (nonlinear phase)
  have hγd : γ * G.deg m ≤ cθ R θ / 2 := by linarith
  obtain ⟨hus, -, -, -, -, h6⟩ := lemma6_cθ G R Sd hγ hsol hm hη0 hηθ hθ.2 hγd ⟨r0, hr0, hr0η⟩
  -- the value `E_m(s_m)/N_m ≈ c_k`
  have hσ : ε0 * L / R.α ≤ s := by
    refine le_trans ?_ hs1
    gcongr
    linarith [min_le_right (δ / 2) (1 / 2)]
  have hEs := hEc s hσ le_rfl
  have hqs : qq (k - 1) (R.α * s / L) = cconst k := by
    apply q_plateau hk
    have : ((k : ℝ) - 1 / 2) * L / R.α ≤ s := hs1
    rw [div_le_iff₀ hα] at this
    rw [le_div_iff₀ hL0]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
    rw [hcast]; nlinarith
  rw [hqs] at hEs
  have hEsv : Ef R (u γ) m s = exp (-R.α * s) * η := by rw [Ef, hus]
  have hpos : 0 < Ef R (u γ) m s / N := by rw [hEsv]; positivity
  have hlg := hlog (x := Ef R (u γ) m s / N) (by
    rw [Real.dist_eq]; exact lt_of_le_of_lt hEs (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  rw [Real.dist_eq] at hlg
  have hlogE : Real.log (Ef R (u γ) m s / N) = -R.α * s + Real.log η - Real.log N := by
    rw [hEsv, Real.log_div (by positivity) hN.ne', Real.log_mul (exp_pos _).ne' hη0.ne',
      Real.log_exp]
  -- κ(η) is small
  have hκ := kappa_bound R hg hθ.2.le hc (cθ_le R hθ) hη0 hηθ.le
  have hκs : K * η / (R.α * cθ R θ) < ε / 3 := by
    rw [hηdef, etag, mul_one_div, div_div, mul_comm (Real.sqrt L), ← div_div]
    calc K / (R.α * cθ R θ) / Real.sqrt L = K / (R.α * cθ R θ) / Real.sqrt L := rfl
      _ < ε / 3 := h2
  have h6s : 2 * γ * G.deg m / (cθ R θ ^ 2 * η) < ε / 3 := by
    rw [hηdef, etag]
    have := deg_nonneg G m
    calc 2 * γ * G.deg m / (cθ R θ ^ 2 * (1 / Real.sqrt L))
        = 2 * G.deg m / cθ R θ ^ 2 * Real.sqrt L * γ := by field_simp
      _ ≤ 2 * G.deg m / cθ R θ ^ 2 * (1 + L) * γ := by gcongr
      _ < ε / 3 := h1
  -- assemble
  have halg := rhs_alg R θ (W := W) hk hγ hL0 hW
  rw [← hNdef] at halg
  rw [Real.dist_eq, sub_zero, ← halg]
  have hh : hfun R η = (1 / R.α) * Real.log η + κ R η := rfl
  have hsplit : hitTime θ (u γ) m -
      (hfun R θ - 1 / R.α * Real.log N - 1 / R.α * Real.log (cconst k)) =
      (hitTime θ (u γ) m - s - hfun R θ + hfun R η) +
        (1 / R.α) * (Real.log (cconst k) - Real.log (Ef R (u γ) m s / N)) - κ R η := by
    rw [hlogE, hh]; field_simp; ring
  rw [hsplit]
  have hmid : |(1 / R.α) * (Real.log (cconst k) - Real.log (Ef R (u γ) m s / N))| < ε / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / R.α), abs_sub_comm,
      one_div_mul_eq_div, div_lt_iff₀ hα]
    linarith
  calc _ ≤ |hitTime θ (u γ) m - s - hfun R θ + hfun R η| +
        |(1 / R.α) * (Real.log (cconst k) - Real.log (Ef R (u γ) m s / N))| + |κ R η| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have := lt_of_le_of_lt h6 h6s
        have := lt_of_le_of_lt hκ hκs
        linarith
    _ = ε := by ring

/-- **Theorem 1, last claim**: regions with `d(m) = ∞` satisfy `u_m ≡ 0`. -/
theorem theorem1_unreached (G : Graph V) (R : Reaction) (Sd : Seeds V)
    (u : ℝ → ℝ → V → ℝ) (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    {m : V} (hr : ¬ ∃ k, Reach G Sd.S k m) :
    ∀ γ, 0 < γ → ∀ t, 0 ≤ t → u γ t m = 0 :=
  fun γ hγ => sol_unreached_zero G R Sd hγ (hu γ hγ) hr


/-- **Corollary 3** (the delay missed by linearisation), from Theorems 1 and 2:
`τ_m − τ^lin_m = (1/α) log(dL/α) + κ(θ) + (1/α) log(W^χ_m/𝒲_m) + o(1) → ∞`. -/
theorem corollary3_full (G : Graph V) (R : Reaction) (Sd : Seeds V) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (U : V → ℝ → ℝ) (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (u : ℝ → ℝ → V → ℝ) (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (ul : ℝ → ℝ → V → ℝ) (hul : ∀ γ, 0 < γ → IsLinSol G R γ Sd.χ (ul γ))
    {m : V} (hm : m ∉ Sd.S) (hr : ∃ k, Reach G Sd.S k m) :
    Tendsto (fun γ => hitTime θ (u γ) m - hitTime θ (ul γ) m
        - FTD.Arrival.cor3RHS R.α (κ R θ) (chainSum G Sd.S (fun s => amp R (U s)) (hop G Sd.S m) m)
            (chainSum G Sd.S Sd.χ (hop G Sd.S m) m) (hop G Sd.S m) γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ => hitTime θ (u γ) m - hitTime θ (ul γ) m) (𝓝[>] 0) atTop := by
  have h1 := theorem1 G R Sd hθ U hU u hu hm hr
  have h2 := theorem2 G R Sd hθ ul hul hm hr
  have hW : 0 < chainSum G Sd.S (fun s => amp R (U s)) (hop G Sd.S m) m := Wt_pos hU hr
  have hWχ : 0 < chainSum G Sd.S Sd.χ (hop G Sd.S m) m := chainSum_pos G Sd.S Sd.pos hr
  exact FTD.Arrival.corollary3 (hθ := hfun R θ) R.α_pos' hθ.1 hW hWχ (one_le_hop G Sd.S hm hr)
    (by rw [hfun]; ring) (fun γ => hitTime θ (u γ) m) (fun γ => hitTime θ (ul γ) m) h1 h2

end FTD.Net
