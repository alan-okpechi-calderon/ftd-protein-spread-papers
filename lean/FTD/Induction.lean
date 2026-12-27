/-
  Paper 1, §4.2 (induction on hop distance) — work package W4.

  Formalisation choices (all documented; none weakens Theorem 1, which is proved in
  `FTD/Theorem1.lean` exactly as stated in the paper):
  * `K` is any constant with `α ≤ K` and `|f x − α x| ≤ K x²` on `[0,1]` (exists by `exists_K`;
    the paper's `K = ½ Lip f'` is one such constant).
  * `D` is any natural number with `d(i) ≤ D` for every reachable region (the paper takes
    the maximum; any such bound works, and in `Theorem1.lean` we use the maximum).
  * `η_γ = L^{-1/2}`, `T_γ = (D+1)L/α` exactly as in the paper.
  * Index shift: the paper's `q_k` is `FTD.Arrival.q (k-1)` (so `q 0 ≡ 1`).
  * The seed rescaling `ζ_s = Z_s/A_s` and the non-seed rescaling `ζ_i = Z_i/(N_i L/α)` are the
    same formula `Z_j / Q_j` with `Q_j := γ^{d(j)} 𝒲_j (L/α)^{d(j)}` (for a seed, `Q_s = A_s`).
  * Statement H(k)(iii) is proved uniformly on `σ ∈ [ε, αT/L]` for every `ε > 0` (not on
    `[0,∞)`).  This is exactly what Step 1 of the next level and §4.3 use (Step 1 only evaluates
    `Z_j` at `t ≤ T`; boundedness on `[0,T]` follows from monotonicity of `Z_j`).  Likewise
    H(k)(ii) is proved uniformly on `[ε, αs_i/L]` for every `ε > 0` for all `k` (the paper's
    `k = 1` form), together with uniform boundedness on `[0, αs_i/L]`; Step 4 splits off `[0,ε]`
    for every `k`, exactly as the paper does for `k = 1`.
  * Times are written unscaled: `σ ∈ [ε, αT/L]` is `t ∈ [εL/α, T]` with `σ = αt/L`.
-/
import FTD.Seeds
import FTD.LinearPhase
import FTD.Prop4
import FTD.Theorem2

open Real Filter Topology MeasureTheory Set

namespace FTD.Net.Ind

open FTD.Net FTD.Net.LP

local notation "qq" => FTD.Arrival.q

/-! ### Facts about `q` -/

lemma q_bounds : ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r → 0 ≤ qq n r ∧ qq n r ≤ (n.factorial : ℝ)
  | 0, r, _ => by simp [FTD.Arrival.q]
  | n + 1, r, hr => by
    have ih := q_bounds n
    have hm : 0 ≤ min r ((n : ℝ) + 1) := le_min hr (by positivity)
    show 0 ≤ ∫ x in (0 : ℝ)..min r ((n : ℝ) + 1), qq n x ∧
      (∫ x in (0 : ℝ)..min r ((n : ℝ) + 1), qq n x) ≤ ((n + 1).factorial : ℝ)
    have hint : IntervalIntegrable (qq n) volume 0 (min r ((n : ℝ) + 1)) :=
      (FTD.Prop4.q_continuous n).intervalIntegrable _ _
    constructor
    · exact intervalIntegral.integral_nonneg hm (fun x hx => (ih x hx.1).1)
    · calc (∫ x in (0 : ℝ)..min r ((n : ℝ) + 1), qq n x)
          ≤ ∫ x in (0 : ℝ)..min r ((n : ℝ) + 1), (n.factorial : ℝ) :=
            intervalIntegral.integral_mono_on hm hint intervalIntegrable_const
              (fun x hx => (ih x hx.1).2)
        _ = min r ((n : ℝ) + 1) * n.factorial := by simp
        _ ≤ ((n : ℝ) + 1) * n.factorial := by
            gcongr; exact min_le_right _ _
        _ = ((n + 1).factorial : ℝ) := by push_cast [Nat.factorial_succ]; ring

lemma q_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ qq n r := (q_bounds n r hr).1
lemma q_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : qq n r ≤ (n.factorial : ℝ) := (q_bounds n r hr).2

/-- `x ↦ ∫₀ˣ q_n` is `n!`-Lipschitz on `[0,∞)`. -/
lemma q_prim_lip (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(∫ r in (0 : ℝ)..x, qq n r) - ∫ r in (0 : ℝ)..y, qq n r| ≤ (n.factorial : ℝ) * |x - y| := by
  have hc := FTD.Prop4.q_continuous n
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := qq n) (C := (n.factorial : ℝ)) (fun r hr => by
      have hr0 : 0 ≤ r := by
        rcases le_total x y with h | h
        · rw [Set.uIoc_of_ge h] at hr; linarith [hr.1]
        · rw [Set.uIoc_of_le h] at hr; linarith [hr.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg n hr0)]; exact q_le n hr0)
  simpa [Real.norm_eq_abs] using this

/-- The value on the plateau: `q (k-1) σ = c_k` for `σ ≥ k − 1`, `k ≥ 1` (Proposition 4). -/
lemma q_plateau {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : ((k - 1 : ℕ) : ℝ) ≤ σ) :
    qq (k - 1) σ = cconst k := by
  rw [FTD.Prop4.q_const' (k - 1) hσ, FTD.Prop4.prop4_value]
  congr 1; omega

lemma cconst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < cconst k := by
  unfold cconst
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-! ### Asymptotics in `L = log(1/γ)` -/

lemma ev_of_L {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∀ᶠ γ in 𝓝[>] (0 : ℝ), P (Lg γ) :=
  FTD.Net.tendsto_Lg.eventually h

lemma ev_pos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ := self_mem_nhdsWithin

lemma tendsto_pow_mul_exp_neg_mul (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => L ^ p * exp (-(c * L))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    (tendsto_id.const_mul_atTop hc)).const_mul (c ^ p)⁻¹
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  simp only [Function.comp, id, mul_pow]
  field_simp

/-- A polynomially bounded quantity times `e^{−cL}` is eventually small. -/
lemma ev_poly_exp {g : ℝ → ℝ} {M : ℝ} (p : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hg : ∀ᶠ L in atTop, |g L| ≤ M * L ^ p) : ∀ᶠ L in atTop, |g L| * exp (-(c * L)) < δ := by
  have h := ((tendsto_pow_mul_exp_neg_mul p hc).const_mul (|M| + 1))
  rw [mul_zero] at h
  filter_upwards [hg, (tendsto_order.1 h).2 δ hδ, eventually_ge_atTop (0 : ℝ)] with L h1 h2 h3
  calc |g L| * exp (-(c * L)) ≤ (|M| + 1) * L ^ p * exp (-(c * L)) := by
        gcongr
        calc |g L| ≤ M * L ^ p := h1
          _ ≤ (|M| + 1) * L ^ p := by gcongr; linarith [le_abs_self M]
    _ < δ := by rw [mul_assoc]; exact h2

lemma ev_inv_sqrt {δ : ℝ} (M : ℝ) (hδ : 0 < δ) : ∀ᶠ L in atTop, M / Real.sqrt L < δ := by
  have h : Tendsto (fun L : ℝ => M / Real.sqrt L) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul M
    rw [mul_zero] at this
    exact this.congr fun L => by simp [div_eq_mul_inv]
  exact (tendsto_order.1 h).2 δ hδ


lemma ev_poly_expL (A : ℝ) (p : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L in atTop, A * (1 + L) ^ p * exp (-(c * L)) < δ := by
  have h := ev_poly_exp (g := fun L => A * (1 + L) ^ p) (M := |A| * 2 ^ p) p hc hδ (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + L) ^ p), mul_assoc]
    gcongr
    calc (1 + L) ^ p ≤ (2 * L) ^ p := by gcongr; linarith
      _ = 2 ^ p * L ^ p := mul_pow _ _ _)
  filter_upwards [h] with L hL
  exact (le_abs_self _).trans_lt (by
    rw [abs_mul (A * (1 + L) ^ p)] at *; simpa [abs_of_pos (exp_pos _)] using hL)

lemma Lg_pos_ev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 1 ≤ Lg γ := ev_of_L (eventually_ge_atTop 1)

lemma gamma_eq {γ : ℝ} (hγ : 0 < γ) : γ = exp (-(1 * Lg γ)) := by
  rw [one_mul, FTD.Net.exp_neg_Lg hγ]

/-! ### Scales -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q = γ^k W (L/α)^k` (the scale of `Z_j` for `d(j) = k`; for a seed `Q = A_s`). -/
noncomputable def Qsc (α γ W : ℝ) (k : ℕ) : ℝ := γ ^ k * W * (Lg γ / α) ^ k
/-- `N = γ^k W (L/α)^{k−1}` (the paper's `N_i`). -/
noncomputable def Nsc (α γ W : ℝ) (k : ℕ) : ℝ := γ ^ k * W * (Lg γ / α) ^ (k - 1)
/-- `T = (D+1)L/α`. -/
noncomputable def Tg (α : ℝ) (D : ℕ) (γ : ℝ) : ℝ := ((D : ℝ) + 1) * Lg γ / α
/-- `η = L^{-1/2}`. -/
noncomputable def etag (γ : ℝ) : ℝ := 1 / Real.sqrt (Lg γ)
/-- `𝓦_i` (the chain sum with seed amplitudes `A_s`, at `k = d(i)`). -/
noncomputable def Wt (G : Graph V) (R : Reaction) (Sd : Seeds V) (U : V → ℝ → ℝ) (i : V) : ℝ :=
  chainSum G Sd.S (fun s => amp R (U s)) (hop G Sd.S i) i

/-- H(k)(iii) for the region `j` (with scale `W` and index `k`), in unscaled time. -/
def ZH (R : Reaction) (u : ℝ → ℝ → V → ℝ) (D : ℕ) (j : V) (W : ℝ) (k : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, ε * Lg γ / R.α ≤ t → t ≤ Tg R.α D γ →
    |Zf R (u γ) j t / Qsc R.α γ W k - qq k (R.α * t / Lg γ)| ≤ ε

lemma Qsc_pos {α γ W : ℝ} (k : ℕ) (hα : 0 < α) (hγ : 0 < γ) (hW : 0 < W) (hL : 0 < Lg γ) :
    0 < Qsc α γ W k := by unfold Qsc; positivity

lemma Nsc_pos {α γ W : ℝ} (k : ℕ) (hα : 0 < α) (hγ : 0 < γ) (hW : 0 < W) (hL : 0 < Lg γ) :
    0 < Nsc α γ W k := by unfold Nsc; positivity

lemma gamma_Qsc {α γ Wi Wj : ℝ} {k : ℕ} (hk : 1 ≤ k) (hWi : Wi ≠ 0) :
    γ * Qsc α γ Wj (k - 1) = Nsc α γ Wi k * (Wj / Wi) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Qsc, Nsc, Nat.add_sub_cancel, pow_succ]
  field_simp

lemma Qsc_eq {α γ W : ℝ} {k : ℕ} (hk : 1 ≤ k) : Qsc α γ W k = Nsc α γ W k * (Lg γ / α) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Qsc, Nsc, Nat.add_sub_cancel, pow_succ]; ring

lemma Nsc_mul_exp {α γ W : ℝ} (k : ℕ) (hγ : 0 < γ) (a : ℝ) :
    Nsc α γ W k * exp (a * Lg γ) = W * (Lg γ / α) ^ (k - 1) * exp ((a - k) * Lg γ) := by
  have h1 : γ ^ k = exp ((k : ℝ) * (-Lg γ)) := by
    rw [Real.exp_natCast_mul, FTD.Net.exp_neg_Lg hγ]
  unfold Nsc
  rw [h1]
  have : exp ((a - k) * Lg γ) = exp ((k : ℝ) * (-Lg γ)) * exp (a * Lg γ) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-! ### Integrability and simple bounds along solutions -/

lemma Ef_intInt {G : Graph V} {R : Reaction} {γ : ℝ} {χ : V → ℝ} {u : ℝ → V → ℝ}
    (hu : IsSol G R γ χ u) (i : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (Ef R u i) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have h1 : ContinuousOn (fun t => u t i) (Ici 0) := hu.continuousOn_comp i
  have h2 : uIcc a b ⊆ Ici 0 := by
    intro x hx; rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; exact le_trans ha hx.1
    · rw [uIcc_of_ge h] at hx; exact le_trans hb hx.1
  exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (h1.mono h2))

lemma Ef_le_exp {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    Ef R u i t ≤ exp (-R.α * t) := by
  have := (sol_mem_Icc G R Sd hγ hu t ht i).2
  unfold Ef; calc exp (-R.α * t) * u t i ≤ exp (-R.α * t) * 1 := by gcongr
    _ = _ := mul_one _

/-- `∫_a^b E_i ≤ e^{−αa}/α` for `0 ≤ a ≤ b` (since `u_i ≤ 1`). -/
lemma int_Ef_tail {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) (i : V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, Ef R u i r ≤ exp (-R.α * a) / R.α := by
  have hα := R.α_pos'
  calc ∫ r in a..b, Ef R u i r ≤ ∫ r in a..b, exp (-R.α * r) :=
        intervalIntegral.integral_mono_on hab (Ef_intInt hu i ha (ha.trans hab))
          ((by fun_prop : Continuous fun r => exp (-R.α * r)).intervalIntegrable a b)
          (fun r hr => Ef_le_exp hγ hu i (ha.trans hr.1))
    _ = ∫ r in Ioc a b, exp (-R.α * r) := intervalIntegral.integral_of_le hab
    _ ≤ ∫ r in Ioi a, exp (-R.α * r) :=
        setIntegral_mono_set (integrableOn_exp_neg_alpha R a)
          (ae_of_all _ fun r => (exp_pos _).le) (ae_of_all _ fun x hx => Ioc_subset_Ioi_self hx)
    _ = exp (-R.α * a) / R.α := integral_exp_neg_alpha R a


lemma T_bounds {α L : ℝ} (D : ℕ) (hα : 0 < α) (hL : 0 ≤ L) :
    0 ≤ ((D : ℝ) + 1) * L / α ∧ ((D : ℝ) + 1) * L / α ≤ (((D : ℝ) + 1) / α + 1) * (1 + L) ∧
      1 + ((D : ℝ) + 1) * L / α ≤ (((D : ℝ) + 1) / α + 1) * (1 + L) := by
  have h0 : 0 ≤ ((D : ℝ) + 1) / α := by positivity
  have e : ((D : ℝ) + 1) * L / α = ((D : ℝ) + 1) / α * L := by ring
  rw [e]
  refine ⟨by positivity, by nlinarith, by nlinarith⟩

lemma Zf_nonneg' {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) (j : V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Zf R v j t :=
  intervalIntegral.integral_nonneg ht fun r hr =>
    mul_nonneg (exp_pos _).le (sol_mem_Icc G R Sd hγ hu r hr.1 j).1

lemma Zf_mono' {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) (j : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Zf R v j s ≤ Zf R v j t := by
  unfold Zf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
    (Ef_intInt hu j le_rfl hs) (Ef_intInt hu j hs (hs.trans hst))]
  have : 0 ≤ ∫ r in s..t, Ef R v j r := intervalIntegral.integral_nonneg hst fun r hr =>
    mul_nonneg (exp_pos _).le (sol_mem_Icc G R Sd hγ hu r (hs.trans hr.1) j).1
  unfold Ef at this ⊢; linarith

lemma Zf_unreached {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) {j : V} (hj : ¬ ∃ k, Reach G Sd.S k j) {t : ℝ}
    (ht : 0 ≤ t) : Zf R v j t = 0 := by
  unfold Zf
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => by
    rw [uIcc_of_le ht] at hr
    simp [Ef, sol_unreached_zero G R Sd hγ hu hj r hr.1])]
  simp

open Classical in
/-- The predecessor set `P(i) = {j : w_ij > 0, d(j) = d(i) − 1}`. -/
noncomputable def Pset (G : Graph V) (S : Finset V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => 0 < G.w i j ∧ (∃ k, Reach G S k j) ∧ hop G S j = hop G S i - 1)

/-- Lemma 3 applied to a region `j` with `d(j) ≥ k ≥ 1`: `Z_j(t) ≤ T (bγ(1+T))^k` on `[0,T]`. -/
lemma Z_far_bound {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) {K : ℝ} (hKα : R.α ≤ K)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2) {k : ℕ} (hk : 1 ≤ k) {j : V}
    (hrj : ∃ k, Reach G Sd.S k j) (hkj : k ≤ hop G Sd.S j) {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hε : γ * (1 + T) ≤ 1 / (2 * bconst G R K)) :
    Zf R v j t ≤ T * (bconst G R K * γ * (1 + T)) ^ k := by
  have hb := bconst_pos (G := G) hKα
  have hbox := sol_mem_Icc G R Sd hγ hu
  have hun : ∀ j, (¬ ∃ k, Reach G Sd.S k j) → ∀ t, 0 ≤ t → v t j = 0 :=
    fun j hj => sol_unreached_zero G R Sd hγ hu hj
  have hρ1 : bconst G R K * γ * (1 + T) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε hb.le
    have h2 : bconst G R K * (1 / (2 * bconst G R K)) = 1 / 2 := by field_simp
    linarith [show bconst G R K * γ * (1 + T) = bconst G R K * (γ * (1 + T)) by ring]
  have hT0 : 0 ≤ T := ht.trans htT
  have hρ0 : 0 ≤ bconst G R K * γ * (1 + T) := by positivity
  have hpt : ∀ r ∈ Icc (0 : ℝ) t, Ef R v j r ≤ (bconst G R K * γ * (1 + T)) ^ k := by
    intro r hr
    have hεr : γ * (1 + r) ≤ 1 / (2 * bconst G R K) :=
      le_trans (by gcongr; linarith [hr.2, htT]) hε
    have h3 := LP.lemma3 hu hγ hbox hKα hg hun hrj (by omega) hr.1 hεr
    calc Ef R v j r = exp (-R.α * r) * v r j := rfl
      _ ≤ exp (-R.α * r) * (bconst G R K ^ hop G Sd.S j * γ ^ hop G Sd.S j *
            (1 + r) ^ hop G Sd.S j * exp (R.α * r)) := by gcongr
      _ = (bconst G R K * γ * (1 + r)) ^ hop G Sd.S j := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp [mul_pow]
      _ ≤ (bconst G R K * γ * (1 + T)) ^ hop G Sd.S j :=
          pow_le_pow_left₀ (by have := hr.1; positivity) (by gcongr; linarith [hr.2, htT]) _
      _ ≤ (bconst G R K * γ * (1 + T)) ^ k := pow_le_pow_of_le_one hρ0 hρ1 hkj
  calc Zf R v j t ≤ ∫ r in (0 : ℝ)..t, (bconst G R K * γ * (1 + T)) ^ k :=
        intervalIntegral.integral_mono_on ht (Ef_intInt hu j le_rfl ht) intervalIntegrable_const hpt
    _ = t * (bconst G R K * γ * (1 + T)) ^ k := by simp
    _ ≤ T * (bconst G R K * γ * (1 + T)) ^ k := by gcongr

/-- Step 1, decomposition of the drive: predecessors plus a nonnegative remainder bounded via
Lemma 3 (in-neighbours with `d(j) = ∞` contribute `0`, those with `d(j) ≥ d(i)` are small). -/
lemma drive_decomp {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) {K : ℝ} (hKα : R.α ≤ K)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2) {i : V}
    (hi1 : 1 ≤ hop G Sd.S i) {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hε : γ * (1 + T) ≤ 1 / (2 * bconst G R K)) :
    ∃ r, 0 ≤ r ∧ r ≤ γ * G.deg i * (T * (bconst G R K * γ * (1 + T)) ^ hop G Sd.S i) ∧
      drive G R γ v i t = ∑ j ∈ Pset G Sd.S i, γ * G.w i j * Zf R v j t + r := by
  classical
  have hT0 : 0 ≤ T := ht.trans htT
  set c := T * (bconst G R K * γ * (1 + T)) ^ hop G Sd.S i with hc
  have hb := bconst_pos (G := G) hKα
  have hc0 : 0 ≤ c := by positivity
  refine ⟨∑ j ∈ Finset.univ.filter (fun j => ¬ (0 < G.w i j ∧ (∃ k, Reach G Sd.S k j) ∧
      hop G Sd.S j = hop G Sd.S i - 1)), γ * G.w i j * Zf R v j t, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg hγ.le (G.nonneg i j)) (Zf_nonneg' hγ hu j ht)
  · have hterm : ∀ j ∈ Finset.univ.filter (fun j => ¬ (0 < G.w i j ∧ (∃ k, Reach G Sd.S k j) ∧
        hop G Sd.S j = hop G Sd.S i - 1)), γ * G.w i j * Zf R v j t ≤ γ * G.w i j * c := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_cases hw : G.w i j = 0
      · simp [hw]
      have hw' : 0 < G.w i j := lt_of_le_of_ne (G.nonneg i j) (Ne.symm hw)
      by_cases hrj : ∃ k, Reach G Sd.S k j
      · have hpj : hop G Sd.S j ≠ hop G Sd.S i - 1 := fun h => hj.2 ⟨hw', hrj, h⟩
        have hle := (hop_le_hop_add_one G Sd.S hw' hrj).2
        have hZ := Z_far_bound hγ hu hKα hg hi1 hrj (by omega) ht htT hε
        exact mul_le_mul_of_nonneg_left hZ (mul_nonneg hγ.le hw'.le)
      · rw [Zf_unreached hγ hu hrj ht, mul_zero]; exact mul_nonneg (mul_nonneg hγ.le hw'.le) hc0
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ (0 < G.w i j ∧ (∃ k, Reach G Sd.S k j) ∧
            hop G Sd.S j = hop G Sd.S i - 1)), γ * G.w i j * c := Finset.sum_le_sum hterm
      _ ≤ ∑ j, γ * G.w i j * c := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun j _ _ => mul_nonneg (mul_nonneg hγ.le (G.nonneg i j)) hc0)
      _ = γ * G.deg i * c := by
            rw [Graph.deg, Finset.mul_sum, Finset.sum_mul]
  · unfold drive
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => 0 < G.w i j ∧ (∃ k, Reach G Sd.S k j) ∧ hop G Sd.S j = hop G Sd.S i - 1)]
    simp only [Pset, mul_assoc]


lemma drive_mono' {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) (i : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    drive G R γ v i s ≤ drive G R γ v i t := by
  unfold drive
  gcongr with j
  · exact G.nonneg i j
  · exact Zf_mono' hγ hu j hs hst

lemma drive_nonneg' {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ drive G R γ v i t :=
  mul_nonneg hγ.le (Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (Zf_nonneg' hγ hu j ht))

lemma not_mem_of_one_le_hop {G : Graph V} {S : Finset V} {i : V} (h : 1 ≤ hop G S i) : i ∉ S :=
  fun hs => by have := hop_seed G S hs; omega

/-- Splitting estimate used in Step 4: an integrand bounded by `B` on `[0,t']` and by `ε'` on
`[a,t']` has `|∫₀^{t'} g| ≤ B a + ε' t'`. -/
lemma int_split_bound {g : ℝ → ℝ} {a t' B ε' : ℝ} (ha : 0 ≤ a) (ht' : 0 ≤ t') (hB0 : 0 ≤ B)
    (hε0 : 0 ≤ ε') (hint : IntervalIntegrable g volume 0 t')
    (hB : ∀ r ∈ Icc 0 t', |g r| ≤ B) (hε : ∀ r, a ≤ r → r ≤ t' → |g r| ≤ ε') :
    |∫ r in (0 : ℝ)..t', g r| ≤ B * a + ε' * t' := by
  rcases le_total t' a with h | h
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t') (C := B)
      (f := g) (fun r hr => by
        rw [uIoc_of_le ht'] at hr; exact hB r ⟨hr.1.le, hr.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht'] at this
    nlinarith
  · have hi1 : IntervalIntegrable g volume 0 a := hint.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le ht']; exact Icc_subset_Icc le_rfl h)
    have hi2 : IntervalIntegrable g volume a t' := hint.mono_set (by
      rw [uIcc_of_le h, uIcc_of_le ht']; exact Icc_subset_Icc ha le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := B)
      (f := g) (fun r hr => by
        rw [uIoc_of_le ha] at hr; exact hB r ⟨hr.1.le, hr.2.trans h⟩)
    have e2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t') (C := ε')
      (f := g) (fun r hr => by
        rw [uIoc_of_le h] at hr; exact hε r hr.1.le hr.2)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha] at e1
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t' - a)] at e2
    calc _ ≤ |∫ r in (0 : ℝ)..a, g r| + |∫ r in a..t', g r| := abs_add_le _ _
      _ ≤ B * a + ε' * (t' - a) := add_le_add e1 e2
      _ ≤ B * a + ε' * t' := by nlinarith

lemma q_succ_eq {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) :
    qq k σ = ∫ r in (0 : ℝ)..min σ (k : ℝ), qq (k - 1) r := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  show (∫ r in (0 : ℝ)..min σ ((n : ℝ) + 1), qq n r) = _
  push_cast; rfl

section Main

variable {G : Graph V} {R : Reaction} {Sd : Seeds V} {U : V → ℝ → ℝ} {u : ℝ → ℝ → V → ℝ}
  {K : ℝ} {D : ℕ}

lemma Wt_pos (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s)) {i : V}
    (hri : ∃ k, Reach G Sd.S k i) : 0 < Wt G R Sd U i :=
  chainSum_pos G Sd.S (fun s hs => (amp_mem (hU s hs) ⟨Sd.pos s hs, Sd.le_one s hs⟩).2.1) hri

lemma Wt_rec {i : V} (hri : ∃ k, Reach G Sd.S k i) (hi1 : 1 ≤ hop G Sd.S i) :
    ∑ j ∈ Pset G Sd.S i, G.w i j * Wt G R Sd U j = Wt G R Sd U i := by
  classical
  unfold Wt
  rw [chainSum_rec G Sd.S _ (not_mem_of_one_le_hop hi1) hri]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2.2.2]

/-- **Step 1** of §4.2: `a_i(σL/α)/N_i − q_k(σ) → 0` uniformly on `[ε, αT/L]`, given H(k−1)(iii)
for the predecessors (for `k = 1` the predecessors are seeds and H(0)(iii) is Lemma 5). -/
lemma drive_conv (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    {k : ℕ} (hk : 1 ≤ k) {i : V} (hri : ∃ k, Reach G Sd.S k i) (hik : hop G Sd.S i = k)
    (IH : ∀ j ∈ Pset G Sd.S i, ZH R u D j (Wt G R Sd U j) (k - 1)) :
    ∀ ε > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, ε * Lg γ / R.α ≤ t → t ≤ Tg R.α D γ →
      |drive G R γ (u γ) i t / Nsc R.α γ (Wt G R Sd U i) k - qq (k - 1) (R.α * t / Lg γ)| ≤ ε := by
  classical
  intro ε hε
  have hα := R.α_pos'
  have hWi := Wt_pos hU hri
  have hb := bconst_pos (G := G) hKα
  set P := Pset G Sd.S i with hPdef
  have hPmem : ∀ j ∈ P, 0 < G.w i j ∧ (∃ k, Reach G Sd.S k j) ∧ hop G Sd.S j = k - 1 :=
    fun j hj => by have := (Finset.mem_filter.1 hj).2; rw [hik] at this; exact this
  have hsum := Wt_rec (R := R) (U := U) hri (by omega)
  set cT := ((D : ℝ) + 1) / R.α + 1 with hcT
  have hcT0 : 0 ≤ cT := by positivity
  have hA := ev_of_L (ev_poly_expL cT 1 one_pos (by positivity : (0 : ℝ) < 1 / (2 * bconst G R K)))
  have hB := ev_of_L (ev_poly_expL (G.deg i * bconst G R K ^ k * cT ^ (k + 1)) (k + 1) one_pos
    (by positivity : (0 : ℝ) < ε / 2 * Wt G R Sd U i * (1 / R.α) ^ (k - 1)))
  filter_upwards [ev_pos, Lg_pos_ev, hA, hB,
    (Finset.eventually_all P).2 (fun j hj => IH j hj (ε / 2) (half_pos hε))]
    with γ hγ hL hA hB hIH
  intro t ht1 ht2
  have hL0 : (0 : ℝ) < Lg γ := by linarith
  rw [← gamma_eq hγ] at hA hB
  obtain ⟨hT0, hT1, hT2⟩ := T_bounds D hα hL0.le
  have hTg : Tg R.α D γ = ((D : ℝ) + 1) * Lg γ / R.α := rfl
  rw [← hTg] at hT0 hT1 hT2
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have hε0 : γ * (1 + Tg R.α D γ) ≤ 1 / (2 * bconst G R K) := by
    calc γ * (1 + Tg R.α D γ) ≤ γ * (cT * (1 + Lg γ)) := by gcongr
      _ = cT * (1 + Lg γ) ^ 1 * γ := by ring
      _ ≤ _ := hA.le
  obtain ⟨r, hr0, hr1, hdec⟩ := drive_decomp hγ (hu γ hγ) hKα hg (i := i) (by omega) ht0 ht2 hε0
  rw [hik] at hr1
  have hN := Nsc_pos k hα hγ hWi hL0
  -- the remainder is at most `(ε/2) N_i`
  have hrN : r / Nsc R.α γ (Wt G R Sd U i) k ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    have hLk : (1 / R.α) ^ (k - 1) ≤ (Lg γ / R.α) ^ (k - 1) := by gcongr
    calc r ≤ γ * G.deg i * (Tg R.α D γ * (bconst G R K * γ * (1 + Tg R.α D γ)) ^ k) := hr1
      _ = γ ^ k * (G.deg i * bconst G R K ^ k * (Tg R.α D γ * (1 + Tg R.α D γ) ^ k) * γ) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ γ ^ k * (G.deg i * bconst G R K ^ k * (cT * (1 + Lg γ) * (cT * (1 + Lg γ)) ^ k) * γ) := by
          have := deg_nonneg G i
          gcongr
      _ = γ ^ k * (G.deg i * bconst G R K ^ k * cT ^ (k + 1) * (1 + Lg γ) ^ (k + 1) * γ) := by
          rw [mul_pow]; ring
      _ ≤ γ ^ k * (ε / 2 * Wt G R Sd U i * (1 / R.α) ^ (k - 1)) := by gcongr
      _ ≤ γ ^ k * (ε / 2 * Wt G R Sd U i * (Lg γ / R.α) ^ (k - 1)) := by gcongr
      _ = ε / 2 * Nsc R.α γ (Wt G R Sd U i) k := by unfold Nsc; ring
  have hterm : ∀ j ∈ P, γ * G.w i j * Zf R (u γ) j t / Nsc R.α γ (Wt G R Sd U i) k =
      (G.w i j * Wt G R Sd U j / Wt G R Sd U i) *
        (Zf R (u γ) j t / Qsc R.α γ (Wt G R Sd U j) (k - 1)) := by
    intro j hj
    have hQ := Qsc_pos (k - 1) hα hγ (Wt_pos hU (hPmem j hj).2.1) hL0
    have h := gamma_Qsc (α := R.α) (γ := γ) (Wj := Wt G R Sd U j) hk hWi.ne'
    have h' : γ * Qsc R.α γ (Wt G R Sd U j) (k - 1) * Wt G R Sd U i =
        Nsc R.α γ (Wt G R Sd U i) k * Wt G R Sd U j := by rw [h]; field_simp
    field_simp
    linear_combination (G.w i j * Zf R (u γ) j t) * h'
  have hcj : ∀ j ∈ P, 0 ≤ G.w i j * Wt G R Sd U j / Wt G R Sd U i := fun j hj => by
    have := Wt_pos hU (hPmem j hj).2.1; have := (hPmem j hj).1; positivity
  rw [← hPdef] at hsum
  have hc1 : ∑ j ∈ P, G.w i j * Wt G R Sd U j / Wt G R Sd U i = 1 := by
    rw [← Finset.sum_div, hsum, div_self hWi.ne']
  have ht1' : ε / 2 * Lg γ / R.α ≤ t := le_trans (by gcongr; linarith) ht1
  rw [hdec, add_div, Finset.sum_div, Finset.sum_congr rfl hterm]
  set q0 := qq (k - 1) (R.α * t / Lg γ)
  have heq : ∑ j ∈ P, G.w i j * Wt G R Sd U j / Wt G R Sd U i *
        (Zf R (u γ) j t / Qsc R.α γ (Wt G R Sd U j) (k - 1)) +
      r / Nsc R.α γ (Wt G R Sd U i) k - q0 =
      ∑ j ∈ P, G.w i j * Wt G R Sd U j / Wt G R Sd U i *
        (Zf R (u γ) j t / Qsc R.α γ (Wt G R Sd U j) (k - 1) - q0) +
      r / Nsc R.α γ (Wt G R Sd U i) k := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]; ring
  rw [heq]
  calc _ ≤ |∑ j ∈ P, G.w i j * Wt G R Sd U j / Wt G R Sd U i *
        (Zf R (u γ) j t / Qsc R.α γ (Wt G R Sd U j) (k - 1) - q0)| +
        |r / Nsc R.α γ (Wt G R Sd U i) k| := abs_add_le _ _
    _ ≤ ∑ j ∈ P, G.w i j * Wt G R Sd U j / Wt G R Sd U i * (ε / 2) + ε / 2 := by
        gcongr
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_nonneg (hcj j hj)]
          exact mul_le_mul_of_nonneg_left (hIH j hj t ht1' ht2) (hcj j hj)
        · rw [abs_of_nonneg (div_nonneg hr0 hN.le)]; exact hrN
    _ = ε := by rw [← Finset.sum_mul, hc1]; ring


/-- The conclusion of Step 1 (equation (3) of the paper) for region `i`, scale `W`, level `k`. -/
def DC (G : Graph V) (R : Reaction) (u : ℝ → ℝ → V → ℝ) (D : ℕ) (i : V) (W : ℝ) (k : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, ε * Lg γ / R.α ≤ t → t ≤ Tg R.α D γ →
    |drive G R γ (u γ) i t / Nsc R.α γ W k - qq (k - 1) (R.α * t / Lg γ)| ≤ ε

/-- Step 1, boundedness: `a_i(t)/N_i ≤ (k−1)! + 1` on `[0,T]` (monotonicity of `a_i`). -/
lemma drive_bound (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ)) {k : ℕ} {i : V} {W : ℝ}
    (hW : 0 < W) (hconv : DC G R u D i W k) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, 0 ≤ t → t ≤ Tg R.α D γ →
      drive G R γ (u γ) i t / Nsc R.α γ W k ≤ ((k - 1).factorial : ℝ) + 1 := by
  have hα := R.α_pos'
  filter_upwards [ev_pos, Lg_pos_ev, hconv 1 one_pos] with γ hγ hL h1
  intro t ht0 htT
  have hL0 : (0 : ℝ) < Lg γ := by linarith
  have hN := Nsc_pos k hα hγ hW hL0
  have hT1 : 1 * Lg γ / R.α ≤ Tg R.α D γ := by
    unfold Tg; gcongr; linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hq := q_le (k - 1) (by unfold Tg; positivity : 0 ≤ R.α * Tg R.α D γ / Lg γ)
  calc drive G R γ (u γ) i t / Nsc R.α γ W k
      ≤ drive G R γ (u γ) i (Tg R.α D γ) / Nsc R.α γ W k := by
        gcongr; exact drive_mono' hγ (hu γ hγ) i ht0 htT
    _ ≤ _ := by linarith [(abs_le.1 (h1 _ hT1 le_rfl)).2]

lemma rhof_mono' {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ v) (i : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    rhof G R γ v i s ≤ rhof G R γ v i t := by
  unfold rhof
  exact mul_le_mul (drive_mono' hγ hu i hs hst) (exp_le_exp.2 (by nlinarith [R.α_pos']))
    (exp_pos _).le (drive_nonneg' hγ hu i (hs.trans hst))

/-- **Step 2** of §4.2 (H(k)(i)): `αs_i/L → k`, in the form `(k−ε)L/α ≤ s_i < (k+ε)L/α`
eventually, together with the fact that `u_i` does reach `η` (so `s_i` is a genuine hitting
time). -/
lemma bracket (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ D)
    {k : ℕ} (hk : 1 ≤ k) {i : V} (hri : ∃ k, Reach G Sd.S k i) (hik : hop G Sd.S i = k)
    {W : ℝ} (hW : 0 < W) (hconv : DC G R u D i W k) :
    ∀ ε > 0, ε ≤ 1 / 2 → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      (k - ε) * Lg γ / R.α ≤ firstTime (etag γ) (u γ) i ∧
      firstTime (etag γ) (u γ) i < (k + ε) * Lg γ / R.α ∧
      ∃ r, 0 ≤ r ∧ etag γ ≤ u γ r i := by
  intro ε hε hε2
  have hα := R.α_pos'
  have hK0 : 0 < K := hα.trans_le hKα
  have hi : i ∉ Sd.S := not_mem_of_one_le_hop (G := G) (by omega)
  have hkD : k ≤ D := hik ▸ hD i hri
  have hck := cconst_pos hk
  set Ca : ℝ := ((k - 1).factorial : ℝ) + 1 with hCa
  have hCa0 : 0 < Ca := by positivity
  have hcs := cstar_pos hKα
  set cT := ((D : ℝ) + 1) / R.α + 1 with hcT
  have hcT0 : 0 ≤ cT := by positivity
  set ε' := min (cconst k / 2) 1 with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) one_pos
  set A0 := cconst k / 2 * W * (1 / R.α) ^ (k - 1) with hA0
  have hA00 : 0 < A0 := by positivity
  have h1 := ev_of_L (ev_inv_sqrt 1 (by unfold eta1; positivity : 0 < eta1 R K))
  have h2 := ev_of_L (ev_poly_expL (exp 1 * G.deg i * cT) 1 one_pos (by norm_num : (0 : ℝ) < 1 / 8))
  have h3 := ev_of_L (eventually_gt_atTop (2 / (A0 * ε)))
  have h4 := ev_of_L (ev_poly_expL (cstar R K * Ca * W * (1 / R.α) ^ (k - 1)) k hε one_pos)
  filter_upwards [ev_pos, Lg_pos_ev, drive_bound hu hW hconv, hconv ε' hε'0, h1, h2, h3, h4]
    with γ hγ hL hbd hcv h1 h2 h3 h4
  have hL0 : (0 : ℝ) < Lg γ := by linarith
  rw [← gamma_eq hγ] at h2
  set L := Lg γ with hLdef
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsqL : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.2 (Or.inr hL)
  set η := etag γ with hηdef
  have hη0 : 0 < η := by rw [hηdef, etag]; positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, etag, div_le_one hsq, Real.one_le_sqrt]; exact hL
  have hηe : η ≤ eta1 R K := by rw [hηdef, etag]; exact h1.le
  set T := Tg R.α D γ with hTdef
  obtain ⟨hT0, hT1, hT2⟩ := T_bounds D hα hL0.le
  have hTe : T = ((D : ℝ) + 1) * L / R.α := rfl
  rw [← hTe] at hT0 hT1 hT2
  have hsol := hu γ hγ
  have hbox := sol_mem_Icc G R Sd hγ hsol
  have hN := Nsc_pos k hα hγ hW hL0
  set tp := ((k : ℝ) + ε) * L / R.α with htp
  set tm := ((k : ℝ) - ε) * L / R.α with htm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkD' : (k : ℝ) ≤ D := by exact_mod_cast hkD
  have htp0 : 0 ≤ tp := by rw [htp]; have : (0 : ℝ) ≤ k + ε := by linarith
                           positivity
  have htpT : tp ≤ T := by rw [htp, hTe]; gcongr; linarith
  have htm0 : 0 ≤ tm := by rw [htm]; have : (0 : ℝ) ≤ k - ε := by linarith
                           positivity
  have htmT : tm ≤ T := by rw [htm, hTe]; gcongr; linarith
  have hdegT : exp 1 * γ * G.deg i * T ≤ 1 / 8 := by
    have := deg_nonneg G i
    calc exp 1 * γ * G.deg i * T ≤ exp 1 * γ * G.deg i * (cT * (1 + L)) := by gcongr
      _ = exp 1 * G.deg i * cT * (1 + L) ^ 1 * γ := by ring
      _ ≤ 1 / 8 := h2.le
  -- (upper) `u_i` reaches `η` before `t₊`
  have hreach : ∃ r, 0 ≤ r ∧ r < tp ∧ η ≤ u γ r i := by
    by_contra hno
    push_neg at hno
    have hc := LP.uext_continuous hsol
    have hsol' := LP.sol_uext hsol
    have hbox' : ∀ t, 0 ≤ t → ∀ j, LP.uext (u γ) t j ∈ Icc (0 : ℝ) 1 := fun t ht j => by
      rw [LP.uext_eq ht]; exact hbox t ht j
    have h4a := LP.lemma4a_c hsol' hγ hbox' hKα hg hc hi hη0 hηe hdegT htp0 htpT
      (fun r hr => by rw [LP.uext_eq hr.1]; exact hno r hr.1 hr.2)
    rw [LP.rhof_uext htp0] at h4a
    -- lower bound on `ρ_i(t₊)`
    have hq : qq (k - 1) (R.α * tp / L) = cconst k := by
      apply q_plateau hk
      rw [htp]; field_simp
      have : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [this]; linarith
    have hd := (abs_le.1 (hcv tp (by rw [htp]; gcongr; exact (min_le_right _ _).trans (by linarith))
      htpT)).1
    rw [hq] at hd
    have hdr : cconst k / 2 * Nsc R.α γ W k ≤ drive G R γ (u γ) i tp := by
      have : cconst k / 2 ≤ drive G R γ (u γ) i tp / Nsc R.α γ W k := by
        linarith [min_le_left (cconst k / 2) 1]
      rwa [le_div_iff₀ hN] at this
    have hNe := Nsc_mul_exp (α := R.α) (W := W) k hγ ((k : ℝ) + ε)
    rw [← hLdef] at hNe
    have hαtp : R.α * tp = ((k : ℝ) + ε) * L := by rw [htp]; field_simp
    have hρ : rhof G R γ (u γ) i tp ≥ cconst k / 2 * (W * (L / R.α) ^ (k - 1) * exp (ε * L)) := by
      rw [rhof, hαtp]
      calc drive G R γ (u γ) i tp * exp (((k : ℝ) + ε) * L)
          ≥ cconst k / 2 * Nsc R.α γ W k * exp (((k : ℝ) + ε) * L) := by gcongr
        _ = cconst k / 2 * (W * (L / R.α) ^ (k - 1) * exp (ε * L)) := by
            rw [mul_assoc, hNe]; ring_nf
    have hbig : 2 * η < cconst k / 2 * (W * (L / R.α) ^ (k - 1) * exp (ε * L)) := by
      have hLk : (1 / R.α) ^ (k - 1) ≤ (L / R.α) ^ (k - 1) := by gcongr
      have hex : 1 + ε * L ≤ exp (ε * L) := by linarith [add_one_le_exp (ε * L)]
      have : 2 < A0 * (1 + ε * L) := by
        have h3' := (div_lt_iff₀ (by positivity : 0 < A0 * ε)).1 h3
        nlinarith
      calc 2 * η ≤ 2 := by linarith
        _ < A0 * (1 + ε * L) := this
        _ ≤ cconst k / 2 * (W * (L / R.α) ^ (k - 1) * exp (ε * L)) := by
            rw [hA0]
            calc cconst k / 2 * W * (1 / R.α) ^ (k - 1) * (1 + ε * L)
                ≤ cconst k / 2 * W * (L / R.α) ^ (k - 1) * exp (ε * L) := by gcongr
              _ = _ := by ring
    linarith
  obtain ⟨r, hr0, hrtp, hrη⟩ := hreach
  have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ η ≤ u γ x i} := ⟨0, fun x hx => hx.1⟩
  refine ⟨?_, lt_of_le_of_lt (csInf_le hbdd ⟨hr0, hrη⟩) hrtp, r, hr0, hrη⟩
  -- (lower) `u_i < η` on `[0, t₋]`
  refine le_csInf ⟨r, hr0, hrη⟩ fun x ⟨hx0, hxη⟩ => ?_
  by_contra hlt
  push_neg at hlt
  have h2c := LP.lemma2c hsol hγ hbox hKα hg hi hx0
  have hρm := rhof_mono' hγ hsol i hx0 hlt.le
  have hdm := hbd tm htm0 htmT
  rw [div_le_iff₀ hN] at hdm
  have hNe := Nsc_mul_exp (α := R.α) (W := W) k hγ ((k : ℝ) - ε)
  rw [← hLdef] at hNe
  have hαtm : R.α * tm = ((k : ℝ) - ε) * L := by rw [htm]; field_simp
  have hsmall : cstar R K * rhof G R γ (u γ) i tm < η := by
    rw [rhof, hαtm]
    have hLk : (L / R.α) ^ (k - 1) * Real.sqrt L ≤ (1 / R.α) ^ (k - 1) * (1 + L) ^ k := by
      have e1 : (L / R.α) ^ (k - 1) = (1 / R.α) ^ (k - 1) * L ^ (k - 1) := by
        rw [← mul_pow]; ring_nf
      rw [e1, mul_assoc]
      gcongr
      calc L ^ (k - 1) * Real.sqrt L ≤ (1 + L) ^ (k - 1) * (1 + L) := by
            gcongr <;> linarith
        _ = (1 + L) ^ k := by rw [← pow_succ]; congr 1; omega
    calc cstar R K * (drive G R γ (u γ) i tm * exp (((k : ℝ) - ε) * L))
        ≤ cstar R K * (Ca * Nsc R.α γ W k * exp (((k : ℝ) - ε) * L)) := by gcongr
      _ = cstar R K * Ca * W * ((L / R.α) ^ (k - 1) * Real.sqrt L) * exp (-(ε * L)) /
            Real.sqrt L := by
          rw [mul_assoc Ca, hNe]; field_simp; ring_nf
      _ ≤ cstar R K * Ca * W * ((1 / R.α) ^ (k - 1) * (1 + L) ^ k) * exp (-(ε * L)) /
            Real.sqrt L := by gcongr
      _ < 1 / Real.sqrt L := by
          gcongr
          calc cstar R K * Ca * W * ((1 / R.α) ^ (k - 1) * (1 + L) ^ k) * exp (-(ε * L))
              = cstar R K * Ca * W * (1 / R.α) ^ (k - 1) * (1 + L) ^ k * exp (-(ε * L)) := by ring
            _ < 1 := h4
      _ = η := by rw [hηdef, etag]
  have := mul_le_mul_of_nonneg_left hρm hcs.le
  linarith


/-- Lemma 4(b) for `u` itself (via the continuous extension), for `0 ≤ t ≤ min(s_i, T)`. -/
lemma lemma4b_on {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} (hγ : 0 < γ)
    {v : ℝ → V → ℝ} (hsol : IsSol G R γ Sd.χ v) {K : ℝ} (hKα : R.α ≤ K)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2) {i : V} (hi : i ∉ Sd.S)
    {η T : ℝ} (hη0 : 0 < η) (hη : η ≤ eta1 R K) (hT : exp 1 * γ * G.deg i * T ≤ 1 / 8)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hts : t ≤ firstTime η v i) :
    (1 - C1 G R K i * (η + γ * T)) * drive G R γ v i t ≤ Ef R v i t ∧
      Ef R v i t ≤ (1 + C1 G R K i * η) * drive G R γ v i t := by
  have hbox := sol_mem_Icc G R Sd hγ hsol
  have hbox' : ∀ t, 0 ≤ t → ∀ j, LP.uext v t j ∈ Icc (0 : ℝ) 1 := fun t ht j => by
    rw [LP.uext_eq ht]; exact hbox t ht j
  have h := LP.lemma4b_c (LP.sol_uext hsol) hγ hbox' hKα hg (LP.uext_continuous hsol) hi hη0 hη
    hT ht htT (fun r hr => by rw [LP.uext_eq hr.1]; exact LP.before_of_le_firstTime hts r hr)
  rwa [LP.Ef_uext ht, LP.drive_uext ht] at h

lemma C1_nonneg {G : Graph V} {R : Reaction} {K : ℝ} (hKα : R.α ≤ K) (i : V) :
    0 ≤ C1 G R K i := by
  have hα := R.α_pos'
  have := deg_nonneg G i
  unfold C1; have : 0 ≤ K := hα.le.trans hKα
  positivity

/-- **Step 3** of §4.2 (H(k)(ii)): `e_i − q_k → 0` uniformly on `[ε, αs_i/L]`, and `e_i` is
bounded on `[0, αs_i/L]`; here `s_i ≤ T` eventually by Step 2. -/
lemma E_conv (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ D)
    {k : ℕ} (hk : 1 ≤ k) {i : V} (hri : ∃ k, Reach G Sd.S k i) (hik : hop G Sd.S i = k)
    {W : ℝ} (hW : 0 < W) (hconv : DC G R u D i W k) :
    (∀ ε > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, ε * Lg γ / R.α ≤ t → t ≤ firstTime (etag γ) (u γ) i →
      |Ef R (u γ) i t / Nsc R.α γ W k - qq (k - 1) (R.α * t / Lg γ)| ≤ ε) ∧
    (∀ᶠ γ in 𝓝[>] (0 : ℝ), firstTime (etag γ) (u γ) i ≤ Tg R.α D γ ∧
      ∀ t, 0 ≤ t → t ≤ firstTime (etag γ) (u γ) i →
        Ef R (u γ) i t / Nsc R.α γ W k ≤ 2 * (((k - 1).factorial : ℝ) + 1)) := by
  have hα := R.α_pos'
  have hK0 : 0 < K := hα.trans_le hKα
  have hi : i ∉ Sd.S := not_mem_of_one_le_hop (G := G) (by omega)
  have hkD : k ≤ D := hik ▸ hD i hri
  have hkD' : (k : ℝ) ≤ D := by exact_mod_cast hkD
  set Ca : ℝ := ((k - 1).factorial : ℝ) + 1 with hCa
  have hCa0 : 0 < Ca := by positivity
  have hC1 := C1_nonneg (G := G) hKα i
  set cT := ((D : ℝ) + 1) / R.α + 1 with hcT
  have hcT0 : 0 ≤ cT := by positivity
  -- common eventual facts: `s_i ≤ T`, Lemma 4 applies, and the error factor is small
  have hcommon : ∀ δ > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ 1 ≤ Lg γ ∧
      firstTime (etag γ) (u γ) i ≤ Tg R.α D γ ∧ etag γ ≤ eta1 R K ∧
      exp 1 * γ * G.deg i * Tg R.α D γ ≤ 1 / 8 ∧ etag γ < δ ∧ γ * Tg R.α D γ < δ ∧
      ∀ t, 0 ≤ t → t ≤ Tg R.α D γ → drive G R γ (u γ) i t / Nsc R.α γ W k ≤ Ca := by
    intro δ hδ
    have h1 := ev_of_L (ev_inv_sqrt 1 (by unfold eta1; positivity : 0 < eta1 R K))
    have h2 := ev_of_L (ev_poly_expL (exp 1 * G.deg i * cT) 1 one_pos
      (by norm_num : (0 : ℝ) < 1 / 8))
    have h3 := ev_of_L (ev_inv_sqrt 1 hδ)
    have h4 := ev_of_L (ev_poly_expL cT 1 one_pos hδ)
    filter_upwards [ev_pos, Lg_pos_ev, bracket hu hKα hg hD hk hri hik hW hconv (1 / 2)
      (by norm_num) le_rfl, drive_bound hu hW hconv, h1, h2, h3, h4]
      with γ hγ hL hbr hbd h1 h2 h3 h4
    have hL0 : (0 : ℝ) < Lg γ := by linarith
    rw [← gamma_eq hγ] at h2 h4
    obtain ⟨hT0, hT1, hT2⟩ := T_bounds D hα hL0.le
    have hTe : Tg R.α D γ = ((D : ℝ) + 1) * Lg γ / R.α := rfl
    rw [← hTe] at hT0 hT1 hT2
    refine ⟨hγ, hL, ?_, ?_, ?_, ?_, ?_, hbd⟩
    · refine hbr.2.1.le.trans ?_
      rw [hTe]; gcongr; linarith
    · rw [etag]; exact h1.le
    · have := deg_nonneg G i
      calc exp 1 * γ * G.deg i * Tg R.α D γ ≤ exp 1 * γ * G.deg i * (cT * (1 + Lg γ)) := by
            gcongr
        _ = exp 1 * G.deg i * cT * (1 + Lg γ) ^ 1 * γ := by ring
        _ ≤ 1 / 8 := h2.le
    · rw [etag]; exact h3
    · calc γ * Tg R.α D γ ≤ γ * (cT * (1 + Lg γ)) := by gcongr
        _ = cT * (1 + Lg γ) ^ 1 * γ := by ring
        _ < δ := h4
  constructor
  · intro ε hε
    have hδ : 0 < ε / (4 * (C1 G R K i + 1) * Ca) := by positivity
    filter_upwards [hcommon _ hδ, hconv (ε / 2) (half_pos hε)] with γ hc hcv
    obtain ⟨hγ, hL, hsT, hηe, hdT, hηδ, hγT, hbd⟩ := hc
    intro t ht1 hts
    have hL0 : (0 : ℝ) < Lg γ := by linarith
    have hη0 : 0 < etag γ := by rw [etag]; positivity
    have ht0 : 0 ≤ t := le_trans (by positivity) ht1
    have htT : t ≤ Tg R.α D γ := hts.trans hsT
    have hN := Nsc_pos k hα hγ hW hL0
    obtain ⟨hlo, hhi⟩ := lemma4b_on hγ (hu γ hγ) hKα hg hi hη0 hηe hdT ht0 htT hts
    have ha0 := drive_nonneg' hγ (hu γ hγ) i ht0
    have haN := hbd t ht0 htT
    have hcv' := hcv t (le_trans (by gcongr; linarith) ht1) htT
    have herr : C1 G R K i * (etag γ + γ * Tg R.α D γ) * Ca ≤ ε / 2 := by
      have hsum : etag γ + γ * Tg R.α D γ ≤ 2 * (ε / (4 * (C1 G R K i + 1) * Ca)) := by linarith
      calc C1 G R K i * (etag γ + γ * Tg R.α D γ) * Ca
          ≤ (C1 G R K i + 1) * (2 * (ε / (4 * (C1 G R K i + 1) * Ca))) * Ca := by
            have hγT0 : 0 ≤ γ * Tg R.α D γ := by unfold Tg; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hsum
              (by linarith [hη0.le]) (by linarith)) hCa0.le
        _ = ε / 2 := by field_simp; ring
    have hdiff : |Ef R (u γ) i t / Nsc R.α γ W k - drive G R γ (u γ) i t / Nsc R.α γ W k| ≤
        ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
      have hγT0 : 0 ≤ γ * Tg R.α D γ := by unfold Tg; positivity
      have e1 : |Ef R (u γ) i t - drive G R γ (u γ) i t| ≤
          C1 G R K i * (etag γ + γ * Tg R.α D γ) * drive G R γ (u γ) i t := by
        rw [abs_le]; constructor <;> nlinarith
      have e2 : drive G R γ (u γ) i t ≤ Ca * Nsc R.α γ W k := by rwa [div_le_iff₀ hN] at haN
      calc _ ≤ C1 G R K i * (etag γ + γ * Tg R.α D γ) * drive G R γ (u γ) i t := e1
        _ ≤ C1 G R K i * (etag γ + γ * Tg R.α D γ) * (Ca * Nsc R.α γ W k) := by
            gcongr
        _ = C1 G R K i * (etag γ + γ * Tg R.α D γ) * Ca * Nsc R.α γ W k := by ring
        _ ≤ ε / 2 * Nsc R.α γ W k := by gcongr
    calc _ = |(Ef R (u γ) i t / Nsc R.α γ W k - drive G R γ (u γ) i t / Nsc R.α γ W k) +
          (drive G R γ (u γ) i t / Nsc R.α γ W k - qq (k - 1) (R.α * t / Lg γ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hdiff hcv'
      _ = ε := by ring
  · have hδ : 0 < 1 / (C1 G R K i + 1) := by positivity
    filter_upwards [hcommon _ hδ] with γ hc
    obtain ⟨hγ, hL, hsT, hηe, hdT, hηδ, hγT, hbd⟩ := hc
    refine ⟨hsT, fun t ht0 hts => ?_⟩
    have hL0 : (0 : ℝ) < Lg γ := by linarith
    have hη0 : 0 < etag γ := by rw [etag]; positivity
    have htT : t ≤ Tg R.α D γ := hts.trans hsT
    have hN := Nsc_pos k hα hγ hW hL0
    obtain ⟨-, hhi⟩ := lemma4b_on hγ (hu γ hγ) hKα hg hi hη0 hηe hdT ht0 htT hts
    have ha0 := drive_nonneg' hγ (hu γ hγ) i ht0
    have haN := hbd t ht0 htT
    have hCη : C1 G R K i * etag γ ≤ 1 := by
      calc C1 G R K i * etag γ ≤ (C1 G R K i + 1) * (1 / (C1 G R K i + 1)) := by
            gcongr; linarith
        _ = 1 := by field_simp
    rw [div_le_iff₀ hN]
    rw [div_le_iff₀ hN] at haN
    nlinarith


/-- **Step 4** of §4.2 (H(k)(iii)): `ζ_i − q_{k+1} → 0` uniformly on `[ε, αT/L]`. -/
lemma Z_step (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ D)
    {k : ℕ} (hk : 1 ≤ k) {i : V} (hri : ∃ k, Reach G Sd.S k i) (hik : hop G Sd.S i = k)
    {W : ℝ} (hW : 0 < W) (hconv : DC G R u D i W k) : ZH R u D i W k := by
  intro ε hε
  have hα := R.α_pos'
  have hi : i ∉ Sd.S := not_mem_of_one_le_hop (G := G) (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Ca2 : ℝ := 2 * (((k - 1).factorial : ℝ) + 1) with hCa2
  set Bq : ℝ := ((k - 1).factorial : ℝ) with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  have hCa20 : 0 ≤ Ca2 := by positivity
  set M : ℝ := Ca2 + 2 * Bq + D + 1 with hMdef
  have hM : 0 < M := by positivity
  set ε' := min (1 / 2) (ε / (2 * M)) with hε'def
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'2 : ε' * M ≤ ε / 2 := by
    have := min_le_right (1 / 2) (ε / (2 * M))
    rw [← hε'def, le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨hE1, hE2⟩ := E_conv hu hKα hg hD hk hri hik hW hconv
  filter_upwards [ev_pos, Lg_pos_ev, bracket hu hKα hg hD hk hri hik hW hconv ε' hε'0 hε'1,
    hE1 ε' hε'0, hE2, ev_of_L (ev_inv_sqrt Ca2 (half_pos hε))] with γ hγ hL hbr hE1 hE2 htail
  intro t ht1 htT
  have hL0 : 0 < Lg γ := by linarith
  set L := Lg γ with hLdef
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  set η := etag γ with hηdef
  have hη0 : 0 < η := by rw [hηdef, etag]; positivity
  set s := firstTime η (u γ) i with hsdef
  set N := Nsc R.α γ W k with hNdef
  have hN : 0 < N := Nsc_pos k hα hγ hW hL0
  have hsol := hu γ hγ
  obtain ⟨hs1, hs2, r0, hr0, hr0η⟩ := hbr
  obtain ⟨hsT, hEb⟩ := hE2
  have hkε : (0 : ℝ) ≤ k - ε' := by linarith
  have hs0 : 0 ≤ s := le_trans (div_nonneg (mul_nonneg hkε hL0.le) hα.le) hs1
  have hus : u γ s i = η := (hit_spec (hsol.continuousOn_comp i)
    (by show u γ 0 i ≤ η; rw [hsol.1, Sd.zero i hi]; exact hη0.le) ⟨r0, hr0, hr0η⟩).2.1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  set t' := min t s with ht'def
  have ht'0 : 0 ≤ t' := le_min ht0 hs0
  have ht't : t' ≤ t := min_le_left _ _
  have ht's : t' ≤ s := min_le_right _ _
  have hTe : Tg R.α D γ = ((D : ℝ) + 1) * L / R.α := rfl
  -- decomposition of `Z_i(t)`
  have hZ : Zf R (u γ) i t = Zf R (u γ) i t' + ∫ r in t'..t, Ef R (u γ) i r :=
    (intervalIntegral.integral_add_adjacent_intervals (Ef_intInt hsol i le_rfl ht'0)
      (Ef_intInt hsol i ht'0 ht0)).symm
  -- the tail beyond `s_i`
  have htl : 0 ≤ R.α / L * (∫ r in t'..t, Ef R (u γ) i r) / N ∧
      R.α / L * (∫ r in t'..t, Ef R (u γ) i r) / N ≤ Ca2 / Real.sqrt L := by
    have hnn : 0 ≤ ∫ r in t'..t, Ef R (u γ) i r := intervalIntegral.integral_nonneg ht't
      fun r hr => mul_nonneg (exp_pos _).le (sol_mem_Icc G R Sd hγ hsol r (ht'0.trans hr.1) i).1
    refine ⟨by positivity, ?_⟩
    rcases le_total t s with hts | hts
    · rw [show t' = t from min_eq_left hts, intervalIntegral.integral_same]; simp; positivity
    · rw [show t' = s from min_eq_right hts]
      have h1 := int_Ef_tail hγ hsol i hs0 hts
      have h2 : Ef R (u γ) i s ≤ Ca2 * N := by
        have := hEb s hs0 le_rfl; rwa [div_le_iff₀ hN] at this
      have h3 : Ef R (u γ) i s = exp (-R.α * s) * η := by rw [Ef, hus]
      have h4 : exp (-R.α * s) ≤ Ca2 * N * Real.sqrt L := by
        rw [h3, hηdef, etag] at h2
        rwa [mul_one_div, div_le_iff₀ hsq] at h2
      have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
      rw [div_le_div_iff₀ hN hsq]
      calc R.α / L * (∫ r in s..t, Ef R (u γ) i r) * Real.sqrt L
          ≤ R.α / L * (exp (-R.α * s) / R.α) * Real.sqrt L := by gcongr
        _ ≤ R.α / L * (Ca2 * N * Real.sqrt L / R.α) * Real.sqrt L := by gcongr
        _ = Ca2 * N * (Real.sqrt L * Real.sqrt L) / L := by field_simp
        _ = Ca2 * N := by rw [hsqsq]; field_simp
  -- (A) the part on `[0, t']`
  have hcv : ∫ r in (0 : ℝ)..t', qq (k - 1) (R.α * r / L) =
      (R.α / L)⁻¹ * ∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r := by
    have := intervalIntegral.integral_comp_mul_left (fun r => qq (k - 1) r) (a := 0) (b := t')
      (by positivity : R.α / L ≠ 0)
    simp only [mul_zero, smul_eq_mul] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun r _ => by ring_nf
  have hqc : Continuous fun r => qq (k - 1) (R.α * r / L) :=
    (FTD.Prop4.q_continuous (k - 1)).comp (by fun_prop)
  have hA : |R.α / L * (Zf R (u γ) i t' / N) - ∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r| ≤
      ε' * (Ca2 + Bq) + ε' * ((D : ℝ) + 1) := by
    have hg1 : IntervalIntegrable (fun r => Ef R (u γ) i r / N - qq (k - 1) (R.α * r / L))
        volume 0 t' := ((Ef_intInt hsol i le_rfl ht'0).div_const N).sub (hqc.intervalIntegrable _ _)
    have hsplit := int_split_bound (a := ε' * L / R.α) (B := Ca2 + Bq) (by positivity) ht'0
      (by positivity) hε'0.le hg1 (fun r hr => by
        have he := hEb r hr.1 (hr.2.trans ht's)
        have he0 : 0 ≤ Ef R (u γ) i r / N :=
          div_nonneg (mul_nonneg (exp_pos _).le (sol_mem_Icc G R Sd hγ hsol r hr.1 i).1) hN.le
        have hq0 := q_nonneg (k - 1) (div_nonneg (mul_nonneg hα.le hr.1) hL0.le)
        have hq1 := q_le (k - 1) (div_nonneg (mul_nonneg hα.le hr.1) hL0.le)
        rw [abs_le]; constructor <;> linarith)
      (fun r hr1 hr2 => hE1 r hr1 (hr2.trans ht's))
    have e1 : Zf R (u γ) i t' / N = ∫ r in (0 : ℝ)..t', Ef R (u γ) i r / N :=
      (intervalIntegral.integral_div N _).symm
    have e2 : ∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r =
        R.α / L * ∫ r in (0 : ℝ)..t', qq (k - 1) (R.α * r / L) := by
      rw [hcv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [e1, e2, ← mul_sub, ← intervalIntegral.integral_sub
      ((Ef_intInt hsol i le_rfl ht'0).div_const N) (hqc.intervalIntegrable _ _), abs_mul,
      abs_of_pos (by positivity : 0 < R.α / L)]
    have ht'T : t' ≤ ((D : ℝ) + 1) * L / R.α := hTe ▸ (ht't.trans htT)
    calc R.α / L * |∫ r in (0 : ℝ)..t', (Ef R (u γ) i r / N - qq (k - 1) (R.α * r / L))|
        ≤ R.α / L * ((Ca2 + Bq) * (ε' * L / R.α) + ε' * t') := by gcongr
      _ ≤ R.α / L * ((Ca2 + Bq) * (ε' * L / R.α) + ε' * (((D : ℝ) + 1) * L / R.α)) := by
          gcongr
      _ = ε' * (Ca2 + Bq) + ε' * ((D : ℝ) + 1) := by field_simp
  -- (B) moving the upper limit from `αt'/L` to `min(αt/L, k)`
  have hB : |(∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r) -
      ∫ r in (0 : ℝ)..min (R.α * t / L) (k : ℝ), qq (k - 1) r| ≤ Bq * ε' := by
    have hm0 : 0 ≤ min (R.α * t / L) (k : ℝ) := le_min (by positivity) (by positivity)
    refine (q_prim_lip (k - 1) (by positivity) hm0).trans ?_
    rw [← hBq]
    gcongr
    have e : R.α / L * t' = min (R.α * t / L) (R.α * s / L) := by
      rw [ht'def, mul_min_of_nonneg _ _ (by positivity : 0 ≤ R.α / L)]; ring_nf
    rw [e]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le hε'0.le ?_
    rw [abs_le]
    constructor
    · have : ((k : ℝ) - ε') * L / R.α ≤ s := hs1
      rw [div_le_iff₀ hα] at this
      have : (k - ε') ≤ R.α * s / L := by rw [le_div_iff₀ hL0]; linarith
      linarith
    · have : s < ((k : ℝ) + ε') * L / R.α := hs2
      rw [lt_div_iff₀ hα] at this
      have : R.α * s / L ≤ k + ε' := by rw [div_le_iff₀ hL0]; linarith
      linarith
  -- assemble
  rw [q_succ_eq hk, Qsc_eq hk, ← hNdef, hZ]
  have e3 : (Zf R (u γ) i t' + ∫ r in t'..t, Ef R (u γ) i r) / (N * (L / R.α)) =
      R.α / L * (Zf R (u γ) i t' / N) + R.α / L * (∫ r in t'..t, Ef R (u γ) i r) / N := by
    field_simp
  rw [e3]
  have htail' : Ca2 / Real.sqrt L ≤ ε / 2 := htail.le
  calc _ = |(R.α / L * (Zf R (u γ) i t' / N) - ∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r) +
        ((∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r) -
          ∫ r in (0 : ℝ)..min (R.α * t / L) (k : ℝ), qq (k - 1) r) +
        R.α / L * (∫ r in t'..t, Ef R (u γ) i r) / N| := by ring_nf
    _ ≤ |R.α / L * (Zf R (u γ) i t' / N) - ∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r| +
        |(∫ r in (0 : ℝ)..(R.α / L) * t', qq (k - 1) r) -
          ∫ r in (0 : ℝ)..min (R.α * t / L) (k : ℝ), qq (k - 1) r| +
        |R.α / L * (∫ r in t'..t, Ef R (u γ) i r) / N| := abs_add_three _ _ _
    _ ≤ (ε' * (Ca2 + Bq) + ε' * ((D : ℝ) + 1)) + Bq * ε' + Ca2 / Real.sqrt L := by
        rw [abs_of_nonneg htl.1]; exact add_le_add (add_le_add hA hB) htl.2
    _ = ε' * M + Ca2 / Real.sqrt L := by rw [hMdef]; ring
    _ ≤ ε := by linarith


/-- H(0)(iii) for the seeds: `Z_s/A_s → 1` uniformly on `[εL/α, ∞)` (Lemma 5). -/
lemma ZH_seed (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ)) {s : V} (hs : s ∈ Sd.S) :
    ZH R u D s (Wt G R Sd U s) 0 := by
  intro ε hε
  have hα := R.α_pos'
  have hx : Sd.χ s ∈ Icc (0 : ℝ) 1 := Sd.mem_Icc s
  have hA := (amp_mem (hU s hs) ⟨Sd.pos s hs, Sd.le_one s hs⟩).2.1
  have hWt : Wt G R Sd U s = amp R (U s) := by
    unfold Wt; rw [hop_seed G Sd.S hs, chainSum_seed G Sd.S _ hs]
  have hδ : 0 < ε * amp R (U s) / 2 := by positivity
  filter_upwards [ev_pos, Lg_pos_ev, lemma5 G R Sd u hu (hU s hs) _ hδ,
    ev_of_L (ev_poly_expL (1 / R.α) 0 hε hδ)] with γ hγ hL h5 hexp
  intro t ht1 _
  have hL0 : (0 : ℝ) < Lg γ := by linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have htail := lemma5_tail (hU s hs) hx ht0
  have hex : exp (-R.α * t) ≤ exp (-(ε * Lg γ)) := by
    apply exp_le_exp.2
    have := (div_le_iff₀ hα).1 ht1
    linarith
  simp only [pow_zero, one_mul, mul_one] at hexp
  rw [hWt, show Qsc R.α γ (amp R (U s)) 0 = amp R (U s) by simp [Qsc]]
  show |Zf R (u γ) s t / amp R (U s) - 1| ≤ ε
  rw [div_sub_one hA.ne', abs_div, abs_of_pos hA, div_le_iff₀ hA]
  have h1 := h5 t ht0
  have h2 : exp (-R.α * t) / R.α ≤ ε * amp R (U s) / 2 := by
    calc exp (-R.α * t) / R.α ≤ exp (-(ε * Lg γ)) / R.α := by gcongr
      _ = 1 / R.α * exp (-(ε * Lg γ)) := by ring
      _ ≤ _ := hexp.le
  calc |Zf R (u γ) s t - amp R (U s)|
      = |(Zf R (u γ) s t - Bf R (U s) t) - (amp R (U s) - Bf R (U s) t)| := by ring_nf
    _ ≤ |Zf R (u γ) s t - Bf R (U s) t| + |amp R (U s) - Bf R (U s) t| := abs_sub _ _
    _ ≤ ε * amp R (U s) / 2 + ε * amp R (U s) / 2 := by
        rw [abs_of_nonneg htail.1]; exact add_le_add h1 (htail.2.trans h2)
    _ = ε * amp R (U s) := by ring

/-- **The induction H(k), k = 0, 1, …** (H(k)(iii) for every region at hop distance `k`). -/
theorem ZH_all (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ D) :
    ∀ n : ℕ, ∀ j, (∃ k, Reach G Sd.S k j) → hop G Sd.S j = n → ZH R u D j (Wt G R Sd U j) n
  | 0, j, hrj, hj => ZH_seed hU hu ((hop_eq_zero_iff G Sd.S hrj).1 hj)
  | n + 1, j, hrj, hj => by
      have hDC := drive_conv (D := D) hU hu hKα hg (k := n + 1) (by omega) hrj hj (fun j' hj' => by
        classical
        have hm := (Finset.mem_filter.1 hj').2
        rw [hj] at hm
        exact ZH_all hU hu hKα hg hD n j' hm.2.1 hm.2.2)
      exact Z_step hu hKα hg hD (by omega) hrj hj (Wt_pos hU hrj) hDC

/-- Step 1 at any region `m` with `d(m) ≥ 1`, using the induction for the predecessors. -/
theorem DC_of (hU : ∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s))
    (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ))
    (hKα : R.α ≤ K) (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hD : ∀ i, (∃ k, Reach G Sd.S k i) → hop G Sd.S i ≤ D) {m : V}
    (hrm : ∃ k, Reach G Sd.S k m) (h1 : 1 ≤ hop G Sd.S m) :
    DC G R u D m (Wt G R Sd U m) (hop G Sd.S m) :=
  drive_conv hU hu hKα hg h1 hrm rfl fun j hj => by
    classical
    have hm := (Finset.mem_filter.1 hj).2
    exact ZH_all hU hu hKα hg hD _ j hm.2.1 hm.2.2

end Main

end FTD.Net.Ind
