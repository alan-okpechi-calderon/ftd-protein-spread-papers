/-
  Paper 1 ("Arrival times of misfolded-protein spread on brain networks"), §2 notation and §4.1:
  constants from (H), the functions κ and h, seed amplitudes, Lemma 5 (the seeds), Lemma 6
  (nonlinear phase), and global existence of solutions (non-vacuity of Theorems 1 and 2).

  Main results: `exists_K`, `exists_cθ`, `cθ`, `cθ_pos`, `cθ_le`, `kint_bound`,
  `kint_intervalIntegrable`, `kappa_bound`, `hasDerivAt_hfun`, `amp_mem`, `lemma5_tail`, `lemma5`,
  `lemma6`, `lemma6_cθ`, `exists_global_sol`, `exists_sol`, `exists_linSol`, `exists_scalarSol`,
  `exists_seeds_and_sols`.

  Formalisation choices.
  * `K` (§2): the paper sets `K := ½ Lip(f′)`.  We prove that some `K ≥ α` with
    `|f(u) − αu| ≤ K u²` on `[0,1]` exists (`exists_K`, with `K = max(Lip f′, α)`); all later
    statements take any such `K` as a hypothesis (the paper's `K` is one of them).
  * `c_θ` (§2): defined literally as `cθ R θ = sInf {f(u)/u : 0 < u ≤ θ}`; `cθ_pos`, `cθ_le`.
    Lemma 6 and the κ bounds are stated for any `c > 0` with `c u ≤ f(u)` on `(0,θ]` (in particular
    for `c_θ`; `lemma6_cθ` is the instance `c = c_θ`).
  * Lemma 5: `B_s` is `Bf R U`.  The convergence `sup_{t≥0}|Z_s − B_s| → 0` is stated as
    `∀ ε > 0, ∀ᶠ γ in 𝓝[>] 0, ∀ t ≥ 0, |Z_s(t) − B_s(t)| ≤ ε`.  The proof uses the paper's
    Grönwall bound (`seed_gronwall`: `|u_s − U_s| ≤ γ δ_s t e^{βt}`, which is `≥` the paper's
    `γδ_s(e^{βt}−1)/β`), and splits at a fixed `T` (chosen from `ε`) instead of `T_s = L/(2β)`.
    The hypothesis `s ∈ S` is not needed (only `u_s(0) = χ_s = U_s(0)` is used) and is omitted.
  * Lemma 6: "`s_i < ∞`" is the hypothesis that `u_i` reaches `η` at some `t ≥ 0`; `s_i` and `τ_i`
    are `firstTime η u i` and `hitTime θ u i`.  We also prove `u_i(s_i) = η`, `τ_i < ∞`,
    `u_i(τ_i) = θ`, `s_i ≤ τ_i`.  Instead of the substitution `∫ dt/u_i = ∫ du/(u u′)` the
    estimate uses that `h(u_i) − t ± C/u_i` (`C = 2γδ_i/c²`) is monotone on `[s_i, τ_i]`; this
    gives exactly the paper's bound `2γδ_i/(c² η)` (even `C(1/η − 1/θ)`).
  * Global existence: the paper notes the (extended) field is globally Lipschitz; Mathlib's
    Picard–Lindelöf is local, so `exists_global_sol` glues local solutions on `[nh, (n+1)h]`
    with the fixed step `h = 1/(2(K+1))`.  No properties of `f` beyond global Lipschitz
    continuity (part of `Reaction`) are used.
-/
import FTD.Basics

open Real Filter Topology MeasureTheory Set

set_option linter.unusedSectionVars false

namespace FTD.Net

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Constants from (H) (paper §2, "Notation from f") -/

section Constants
variable (R : Reaction)

lemma Reaction.f_continuous : Continuous R.f := R.f_lip.continuous

lemma Reaction.α_pos' : 0 < R.α := R.α_pos

/-- **The constant `K`** (paper §2): `|f(u) − αu| ≤ K u²` on `[0,1]`, with `K ≥ α`.
The paper takes `K = ½ Lip(f′)` and derives `K ≥ α` from `f(1) = 0`; we prove existence of such a
`K` from `f ∈ C^{1,1}` (mean value inequality applied to `f(u) − αu`, whose derivative
`f′(u) − f′(0)` is bounded by `Lip(f′) u`). -/
theorem exists_K : ∃ K : ℝ, R.α ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2 := by
  obtain ⟨C, hC⟩ := R.f'_lip
  refine ⟨max (C : ℝ) R.α, le_max_right _ _, fun x hx => ?_⟩
  have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hx.2
  have hd : ∀ y ∈ Icc (0 : ℝ) x, HasDerivWithinAt (fun y => R.f y - R.α * y)
      (R.f' y - R.α) (Icc 0 x) y := by
    intro y hy
    have h2 : HasDerivWithinAt (fun y => R.α * y) R.α (Icc 0 x) y := by
      simpa using ((hasDerivAt_id y).const_mul R.α).hasDerivWithinAt
    exact ((R.hasDeriv y (hsub hy)).mono hsub).sub h2
  have hb : ∀ y ∈ Ico (0 : ℝ) x, ‖R.f' y - R.α‖ ≤ C * x := by
    intro y hy
    have h1 := hC.dist_le_mul y (hsub (Ico_subset_Icc_self hy)) 0 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at h1
    rw [Real.norm_eq_abs, Reaction.α]
    calc |R.f' y - R.f' 0| ≤ C * y := h1
      _ ≤ C * x := by gcongr; exact hy.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb x (right_mem_Icc.mpr hx.1)
  simp only [R.f_zero, mul_zero, sub_zero, Real.norm_eq_abs] at this
  calc |R.f x - R.α * x| ≤ C * x * x := this
    _ = C * x ^ 2 := by ring
    _ ≤ max (C : ℝ) R.α * x ^ 2 := by gcongr; exact le_max_left _ _

/-- `f(u)/u ≥ α/2` near `0⁺` (from `f(0) = 0`, `f′(0) = α`). -/
lemma exists_near_zero : ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) δ, R.α / 2 * u ≤ R.f u := by
  have h := (R.hasDeriv 0 (by simp)).isLittleO.def (show 0 < R.α / 2 by linarith [R.α_pos'])
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hball⟩ := h
  refine ⟨min δ 1, lt_min hδ one_pos, fun u hu => ?_⟩
  have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, (hu.2.trans_le (min_le_right _ _)).le⟩
  have := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_le (min_le_left _ _)) hu1
  simp only [R.f_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hu.1] at this
  have h2 := neg_abs_le (R.f u - u * R.f' 0)
  have hα : R.α = R.f' 0 := rfl
  rw [hα] at this ⊢; nlinarith

/-- **The constant `c_θ`** (paper §2): for `θ ∈ (0,1)` there is `c > 0` with `c u ≤ f(u)` on
`(0, θ]`. (Continuity of `f(u)/u` on `(0,θ]`, limit `α` at `0`, compactness.) -/
theorem exists_cθ {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ c > 0, ∀ u ∈ Ioc 0 θ, c * u ≤ R.f u := by
  obtain ⟨δ, hδ, hnear⟩ := exists_near_zero R
  set a := min (δ / 2) θ
  have ha : 0 < a := lt_min (by linarith) hθ.1
  have hcpt : IsCompact (Icc a θ) := isCompact_Icc
  have hne : (Icc a θ).Nonempty := ⟨θ, min_le_right _ _, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := hcpt.exists_isMinOn hne R.f_continuous.continuousOn
  have hfx : 0 < R.f x := R.f_pos x ⟨ha.trans_le hx.1, hx.2.trans_lt hθ.2⟩
  refine ⟨min (R.α / 2) (R.f x), lt_min (by linarith [R.α_pos']) hfx, fun u hu => ?_⟩
  by_cases hud : u < δ / 2
  · calc min (R.α / 2) (R.f x) * u ≤ R.α / 2 * u :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hu.1.le
      _ ≤ R.f u := hnear u ⟨hu.1, by linarith⟩
  · have hua : u ∈ Icc a θ := ⟨(min_le_left _ _).trans (not_lt.mp hud), hu.2⟩
    calc min (R.α / 2) (R.f x) * u ≤ R.f x * u :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hu.1.le
      _ ≤ R.f x * 1 := by gcongr; exact hu.2.trans hθ.2.le
      _ = R.f x := mul_one _
      _ ≤ R.f u := hmin hua

/-- The paper's `c_θ := inf_{0<u≤θ} f(u)/u`. -/
noncomputable def cθ (θ : ℝ) : ℝ := sInf ((fun u => R.f u / u) '' Ioc 0 θ)

theorem cθ_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < cθ R θ := by
  obtain ⟨c, hc, hcf⟩ := exists_cθ R hθ
  refine hc.trans_le (le_csInf ⟨_, θ, ⟨hθ.1, le_rfl⟩, rfl⟩ ?_)
  rintro _ ⟨u, hu, rfl⟩
  rw [le_div_iff₀ hu.1]; exact hcf u hu

theorem cθ_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∀ u ∈ Ioc 0 θ, cθ R θ * u ≤ R.f u := by
  intro u hu
  have hb : BddBelow ((fun u => R.f u / u) '' Ioc 0 θ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact div_nonneg (f_nonneg R ⟨hv.1.le, hv.2.trans hθ.2.le⟩) hv.1.le
  have := csInf_le hb ⟨u, hu, rfl⟩
  rw [← le_div_iff₀ hu.1]; exact this

/-- `K ≥ 0` (indeed `K ≥ α`) for any `K` as in (H), from the bound at `x = 1`. -/
lemma K_nonneg {K : ℝ} (hK : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2) : 0 ≤ K := by
  have := hK 1 (by simp)
  have h0 := abs_nonneg (R.f 1 - R.α * 1)
  nlinarith

/-! ### The functions `κ` and `h` (paper §2) -/

/-- The integrand of `κ`: `1/f(v) − 1/(αv)`. -/
noncomputable def kint (v : ℝ) : ℝ := 1 / R.f v - 1 / (R.α * v)

lemma kappa_eq (u : ℝ) : κ R u = ∫ v in (0 : ℝ)..u, kint R v := rfl

lemma kint_measurable : Measurable (kint R) := by
  unfold kint
  exact (measurable_const.div R.f_continuous.measurable).sub
    (measurable_const.div (measurable_const.mul measurable_id))

lemma kint_continuousOn : ContinuousOn (kint R) (Ioo 0 1) := by
  unfold kint
  refine (continuousOn_const.div R.f_continuous.continuousOn
    (fun v hv => (R.f_pos v hv).ne')).sub (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id) (fun v hv => ?_))
  exact (mul_pos R.α_pos' hv.1).ne'

/-- **Bound on the `κ` integrand** (paper §2): `|1/f(v) − 1/(αv)| ≤ K/(α c_θ)` on `(0,θ]`. -/
theorem kint_bound {K c θ : ℝ} (hK : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hθ1 : θ ≤ 1) (hc : 0 < c) (hcf : ∀ u ∈ Ioc 0 θ, c * u ≤ R.f u) :
    ∀ v ∈ Ioc 0 θ, |kint R v| ≤ K / (R.α * c) := by
  intro v hv
  have hα := R.α_pos'
  have hfv : 0 < R.f v := lt_of_lt_of_le (mul_pos hc hv.1) (hcf v hv)
  have hav : 0 < R.α * v := mul_pos hα hv.1
  have hK0 := K_nonneg R hK
  have hb := hK v ⟨hv.1.le, hv.2.trans hθ1⟩
  unfold kint
  rw [div_sub_div _ _ hfv.ne' hav.ne', abs_div, abs_of_pos (mul_pos hfv hav),
    div_le_div_iff₀ (mul_pos hfv hav) (mul_pos hα hc)]
  have h1 : |1 * (R.α * v) - R.f v * 1| = |R.f v - R.α * v| := by
    rw [abs_sub_comm]; ring_nf
  rw [h1]
  have h2 : c * v * (R.α * v) ≤ R.f v * (R.α * v) :=
    mul_le_mul_of_nonneg_right (hcf v hv) hav.le
  calc |R.f v - R.α * v| * (R.α * c) ≤ K * v ^ 2 * (R.α * c) :=
        mul_le_mul_of_nonneg_right hb (mul_pos hα hc).le
    _ = K * (c * v * (R.α * v)) := by ring
    _ ≤ K * (R.f v * (R.α * v)) := mul_le_mul_of_nonneg_left h2 hK0

/-- The `κ` integrand is integrable on `[0, θ]` for `θ ∈ (0,1)` (the paper's "the integral
converges"). -/
theorem kint_intervalIntegrable {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (kint R) volume 0 θ := by
  obtain ⟨K, -, hK⟩ := exists_K R
  obtain ⟨c, hc, hcf⟩ := exists_cθ R hθ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le]
  refine Measure.integrableOn_of_bounded (M := K / (R.α * c)) (by simp)
    (kint_measurable R).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_
  rw [Real.norm_eq_abs]; exact kint_bound R hK hθ.2.le hc hcf v hv

/-- **`|κ(η)| ≤ Kη/(α c_θ)`** for `0 < η ≤ θ` (paper §4.1, after Lemma 6). -/
theorem kappa_bound {K c θ η : ℝ} (hK : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hθ1 : θ ≤ 1) (hc : 0 < c) (hcf : ∀ u ∈ Ioc 0 θ, c * u ≤ R.f u) (hη : 0 < η) (hηθ : η ≤ θ) :
    |κ R η| ≤ K * η / (R.α * c) := by
  rw [kappa_eq, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (f := kint R)
    (C := K / (R.α * c)) (fun v hv => by
      rw [uIoc_of_le hη.le] at hv
      rw [Real.norm_eq_abs]
      exact kint_bound R hK hθ1 hc hcf v ⟨hv.1, hv.2.trans hηθ⟩)
  rw [sub_zero, abs_of_pos hη] at this
  calc _ ≤ _ := this
    _ = K * η / (R.α * c) := by ring

/-- **`h′ = 1/f`** on `(0,1)` (paper §2). -/
theorem hasDerivAt_hfun {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hfun R) (1 / R.f u) u := by
  have hα := R.α_pos'
  have hk : HasDerivAt (κ R) (kint R u) u :=
    intervalIntegral.integral_hasDerivAt_right (kint_intervalIntegrable R hu)
      ((kint_continuousOn R).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      ((kint_continuousOn R).continuousAt (isOpen_Ioo.mem_nhds hu))
  have hl : HasDerivAt (fun x => (1 / R.α) * Real.log x) ((1 / R.α) * u⁻¹) u :=
    (Real.hasDerivAt_log hu.1.ne').const_mul _
  have := hl.add hk
  have he : hfun R = fun x => (1 / R.α) * Real.log x + κ R x := rfl
  rw [he]
  convert this using 1
  unfold kint
  field_simp
  ring

/-! ### Seed amplitudes (paper §2, "Seed amplitudes") -/

lemma integrableOn_exp_neg_alpha (a : ℝ) :
    IntegrableOn (fun t => exp (-R.α * t)) (Ioi a) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr R.α_pos') a

lemma integral_exp_neg_alpha (a : ℝ) :
    ∫ t in Ioi a, exp (-R.α * t) = exp (-R.α * a) / R.α := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr R.α_pos') a, neg_div, div_neg, neg_neg]

end Constants

section Amp
variable {R : Reaction} {x₀ : ℝ} {U : ℝ → ℝ}

lemma IsScalarSol.integrableOn (hU : IsScalarSol R x₀ U) (hx : x₀ ∈ Icc (0 : ℝ) 1) (a : ℝ)
    (ha : 0 ≤ a) : IntegrableOn (fun t => exp (-R.α * t) * U t) (Ioi a) := by
  refine Integrable.mono' (integrableOn_exp_neg_alpha R a) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by fun_prop)).mul
      (hU.continuousOn.mono fun t ht => ha.trans (le_of_lt ht))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hUt := hU.mem_Icc hx t (ha.trans (le_of_lt ht))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (hx.1.trans hUt.1)]
    exact mul_le_of_le_one_right (exp_pos _).le hUt.2

/-- **`A_s ∈ (0, 1/α]`** (paper §2) for `χ_s ∈ (0,1]`; in fact `A_s ≥ χ_s/α`. -/
theorem amp_mem (hU : IsScalarSol R x₀ U) (hx : x₀ ∈ Ioc (0 : ℝ) 1) :
    x₀ / R.α ≤ amp R U ∧ amp R U ∈ Ioc 0 (1 / R.α) := by
  have hα := R.α_pos'
  have hx' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hI := hU.integrableOn hx' 0 le_rfl
  have hlow : x₀ / R.α ≤ amp R U := by
    have h1 : ∫ t in Ioi (0:ℝ), x₀ * exp (-R.α * t) = x₀ / R.α := by
      rw [integral_const_mul, integral_exp_neg_alpha R 0]; simp [div_eq_mul_inv]
    rw [← h1]
    refine setIntegral_mono_on ((integrableOn_exp_neg_alpha R 0).const_mul x₀) hI
      measurableSet_Ioi fun t ht => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hU.mem_Icc hx' t (le_of_lt ht)).1 (exp_pos _).le
  have hup : amp R U ≤ 1 / R.α := by
    have h1 := integral_exp_neg_alpha R 0
    simp only [mul_zero, exp_zero] at h1
    rw [← h1]
    refine setIntegral_mono_on hI (integrableOn_exp_neg_alpha R 0) measurableSet_Ioi fun t ht => ?_
    exact mul_le_of_le_one_right (exp_pos _).le (hU.mem_Icc hx' t (le_of_lt ht)).2
  exact ⟨hlow, lt_of_lt_of_le (div_pos hx.1 hα) hlow, hup⟩

end Amp

/-! ### Coupling bounds -/

lemma coupling_abs_le (G : Graph V) {x : V → ℝ} (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) (i : V) :
    |∑ j, G.w i j * (x j - x i)| ≤ G.deg i := by
  unfold Graph.deg
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (G.nonneg i j)]
  refine mul_le_of_le_one_right (G.nonneg i j) ?_
  rw [abs_le]; constructor <;> linarith [(hx j).1, (hx j).2, (hx i).1, (hx i).2]

lemma coupling_ge (G : Graph V) {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) (i : V) :
    -(G.deg i * x i) ≤ ∑ j, G.w i j * (x j - x i) := by
  unfold Graph.deg
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [G.nonneg i j, hx j]

/-! ### Lemma 5 (the seeds) -/

/-- `B_s(t) = ∫₀ᵗ e^{−αr} U_s(r) dr` (paper Lemma 5). -/
noncomputable def Bf (R : Reaction) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, exp (-R.α * r) * U r

/-- **Lemma 5, second claim**: `0 ≤ A_s − B_s(t) ≤ e^{−αt}/α` for `t ≥ 0`. -/
theorem lemma5_tail {R : Reaction} {x₀ : ℝ} {U : ℝ → ℝ} (hU : IsScalarSol R x₀ U)
    (hx : x₀ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ amp R U - Bf R U t ∧ amp R U - Bf R U t ≤ exp (-R.α * t) / R.α := by
  have hI := hU.integrableOn hx 0 le_rfl
  have hsplit : amp R U = Bf R U t + ∫ r in Ioi t, exp (-R.α * r) * U r := by
    unfold amp Bf
    rw [intervalIntegral.integral_of_le ht, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]
  rw [hsplit, add_sub_cancel_left]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
    exact mul_nonneg (exp_pos _).le (hx.1.trans (hU.mem_Icc hx r (ht.trans (le_of_lt hr))).1)
  · rw [← integral_exp_neg_alpha R t]
    refine setIntegral_mono_on (hU.integrableOn hx t ht) (integrableOn_exp_neg_alpha R t)
      measurableSet_Ioi fun r hr => ?_
    exact mul_le_of_le_one_right (exp_pos _).le (hU.mem_Icc hx r (ht.trans (le_of_lt hr))).2

/-- `gronwallBound 0 K ε x ≤ ε x e^{Kx}` for `x, ε, K ≥ 0`. -/
lemma gronwallBound_le {K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε x ≤ ε * x * exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · rw [← h, gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have h1 := Real.add_one_le_exp (-(K * x))
    have h2 : exp (K * x) - 1 ≤ K * x * exp (K * x) := by
      have h3 : exp (-(K * x)) * exp (K * x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [exp_pos (K * x)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_left h2 hε]

/-- Grönwall estimate of Lemma 5: `|u_s(t) − U_s(t)| ≤ γ δ_s t e^{βt}`, `β = Lip f`
(the paper writes the equivalent `γδ_s(e^{βt} − 1)/β`). -/
theorem seed_gronwall (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) {s : V} {U : ℝ → ℝ}
    (hU : IsScalarSol R (Sd.χ s) U) {t : ℝ} (ht : 0 ≤ t) :
    |u t s - U t| ≤ γ * G.deg s * t * exp (R.lip * t) := by
  have hbox := sol_mem_Icc G R Sd hγ hu
  have hdeg : 0 ≤ G.deg s := Finset.sum_nonneg fun j _ => G.nonneg s j
  have := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ x => R.f x) (s := fun _ => univ)
    (K := R.lip) (f := fun r => u r s) (g := U)
    (f' := fun r => γ * ∑ j, G.w s j * (u r j - u r s) + R.f (u r s))
    (g' := fun r => R.f (U r)) (a := 0) (b := t) (εf := γ * G.deg s) (εg := 0) (δ := 0)
    (fun _ _ => R.f_lip.lipschitzOnWith)
    ((hu.continuousOn_comp s).mono Icc_subset_Ici_self)
    (fun r hr => (hu.hasDerivWithinAt_comp s hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => by
      rw [Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (coupling_abs_le G (hbox r hr.1) s) hγ.le)
    (fun _ _ => mem_univ _)
    (hU.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr => (hU.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r _ => by simp)
    (fun _ _ => mem_univ _)
    (by rw [hu.1, hU.1, dist_self])
    t (right_mem_Icc.mpr ht)
  rw [Real.dist_eq, add_zero, sub_zero] at this
  exact this.trans (gronwallBound_le R.lip.coe_nonneg (mul_nonneg hγ.le hdeg))

/-- Uniform bound used for Lemma 5: if `|g| ≤ M` on `[0,T]` and `|g| ≤ 1` on `[0,∞)`, then
`|∫₀ᵗ e^{−αr} g(r) dr| ≤ M T + e^{−αT}/α` for every `t ≥ 0`. -/
lemma integral_split_bound (R : Reaction) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {M T : ℝ} (hT : 0 ≤ T) (hM : ∀ r ∈ Icc 0 T, |g r| ≤ M) (h1 : ∀ r, 0 ≤ r → |g r| ≤ 1) :
    ∀ t, 0 ≤ t → |∫ r in (0 : ℝ)..t, exp (-R.α * r) * g r| ≤ M * T + exp (-R.α * T) / R.α := by
  have hα := R.α_pos'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun r => exp (-R.α * r) * g r) volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine (Continuous.continuousOn (by fun_prop)).mul (hg.mono fun r hr => ?_)
    exact (le_min ha hb).trans hr.1
  have hsmall : ∀ t, 0 ≤ t → t ≤ T → |∫ r in (0 : ℝ)..t, exp (-R.α * r) * g r| ≤ M * T := by
    intro t ht htT
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun r => exp (-R.α * r) * g r) (C := M) (fun r hr => by
        rw [uIoc_of_le ht] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        have he : exp (-R.α * r) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hr.1])
        calc exp (-R.α * r) * |g r| ≤ 1 * M :=
              mul_le_mul he (hM r ⟨hr.1.le, hr.2.trans htT⟩) (abs_nonneg _) zero_le_one
          _ = M := one_mul M)
    rw [sub_zero, abs_of_nonneg ht] at this
    exact this.trans (mul_le_mul_of_nonneg_left htT hM0)
  intro t ht
  by_cases htT : t ≤ T
  · exact (hsmall t ht htT).trans (le_add_of_nonneg_right (div_nonneg (exp_pos _).le hα.le))
  push Not at htT
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT) (hint T t hT ht)]
  refine (abs_add_le _ _).trans (add_le_add (hsmall T hT le_rfl) ?_)
  have hderiv : ∀ x ∈ uIcc T t, HasDerivAt (fun r => -exp (-R.α * r) / R.α) (exp (-R.α * x)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul (-R.α)).exp).neg.div_const R.α
    convert this using 1
    · funext r; simp [neg_div]
    · simp; field_simp
  have hce : Continuous fun r : ℝ => exp (-R.α * r) := by fun_prop
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hce.intervalIntegrable _ _)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le htT.le (Eventually.of_forall fun r hr => ?_)
    (hce.intervalIntegrable _ _)).trans ?_
  · show ‖exp (-R.α * r) * g r‖ ≤ exp (-R.α * r)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (h1 r (hT.trans hr.1.le))
  · rw [hE]
    have := div_pos (exp_pos (-R.α * t)) hα
    rw [neg_div, neg_div]; linarith

/-- **Lemma 5, first claim**: `sup_{t ≥ 0} |Z_s(t) − B_s(t)| → 0` as `γ → 0⁺`, for a family of
solutions `u γ` of (1) with the given seeds and the scalar seed solution `U_s`.
(The paper states it for `s ∈ S`; the proof only uses `U_s(0) = χ_s = u_s(0)`, so the
hypothesis `s ∈ S` is not needed and is omitted.) -/
theorem lemma5 (G : Graph V) (R : Reaction) (Sd : Seeds V) (u : ℝ → ℝ → V → ℝ)
    (hu : ∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ)) {s : V} {U : ℝ → ℝ}
    (hU : IsScalarSol R (Sd.χ s) U) :
    ∀ ε > 0, ∀ᶠ γ in 𝓝[>] 0, ∀ t, 0 ≤ t → |Zf R (u γ) s t - Bf R U t| ≤ ε := by
  intro ε hε
  have hα := R.α_pos'
  -- choose `T ≥ 0` with `e^{−αT}/α ≤ ε/2`
  have hlim : Tendsto (fun T => exp (-R.α * T) / R.α) atTop (𝓝 0) := by
    have := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    simpa using this.div_const R.α
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (ge_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 0)).exists
  set C := G.deg s * T * exp (R.lip * T) * T
  have hC : Tendsto (fun γ => γ * C) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const C
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hC.eventually (ge_mem_nhds (half_pos hε)))]
    with γ hγ hγC
  have hγ : 0 < γ := hγ
  intro t ht
  have hsol := hu γ hγ
  have hbox := sol_mem_Icc G R Sd hγ hsol
  have hx : Sd.χ s ∈ Icc (0 : ℝ) 1 := Sd.mem_Icc s
  have hdeg : 0 ≤ G.deg s := Finset.sum_nonneg fun j _ => G.nonneg s j
  have hgc : ContinuousOn (fun r => u γ r s - U r) (Ici 0) :=
    (hsol.continuousOn_comp s).sub hU.continuousOn
  have hdiff : Zf R (u γ) s t - Bf R U t = ∫ r in (0 : ℝ)..t, exp (-R.α * r) * (u γ r s - U r) := by
    unfold Zf Ef Bf
    have hc : ∀ g : ℝ → ℝ, ContinuousOn g (Ici 0) →
        IntervalIntegrable (fun r => exp (-R.α * r) * g r) volume 0 t := fun g hg =>
      ContinuousOn.intervalIntegrable ((Continuous.continuousOn (by fun_prop)).mul
        (hg.mono fun r hr => by rw [uIcc_of_le ht] at hr; exact hr.1))
    rw [← intervalIntegral.integral_sub (hc _ (hsol.continuousOn_comp s)) (hc _ hU.continuousOn)]
    congr 1; ext r; ring
  rw [hdiff]
  have hbound := integral_split_bound R hgc (M := γ * G.deg s * T * exp (R.lip * T)) hT0
    (fun r hr => (seed_gronwall G R Sd hγ hsol hU hr.1).trans (by
      have := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 R.lip.coe_nonneg)
      have h1 : 0 ≤ γ * G.deg s := mul_nonneg hγ.le hdeg
      calc γ * G.deg s * r * exp (R.lip * r) ≤ γ * G.deg s * T * exp (R.lip * r) := by
            gcongr; exact hr.2
        _ ≤ γ * G.deg s * T * exp (R.lip * T) := by gcongr))
    (fun r hr => by
      have h1 := hbox r hr s
      have h2 := hU.mem_Icc hx r hr
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hx.1])
    t ht
  calc _ ≤ _ := hbound
    _ = γ * C + exp (-R.α * T) / R.α := by simp only [C]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hγC hT
    _ = ε := add_halves ε


/-! ### Lemma 6 (nonlinear phase) -/

/-- First hitting time of a level by a continuous function starting below it. -/
lemma hit_spec {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {θ : ℝ} (h0 : g 0 ≤ θ)
    (hex : ∃ t, 0 ≤ t ∧ θ ≤ g t) :
    0 ≤ sInf {t | 0 ≤ t ∧ θ ≤ g t} ∧ g (sInf {t | 0 ≤ t ∧ θ ≤ g t}) = θ ∧
      ∀ t, 0 ≤ t → t < sInf {t | 0 ≤ t ∧ θ ≤ g t} → g t < θ := by
  set A := {t | 0 ≤ t ∧ θ ≤ g t}
  have hne : A.Nonempty := hex
  have hbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
  have hτ0 : 0 ≤ sInf A := le_csInf hne fun t ht => ht.1
  have hlt : ∀ t, 0 ≤ t → t < sInf A → g t < θ := by
    intro t ht htA
    by_contra h
    exact absurd (csInf_le hbdd ⟨ht, not_lt.mp h⟩) (not_le.mpr htA)
  have hclosed : IsClosed A := by
    have := hg.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := θ))
    convert this using 1
    ext t; simp [A]
  have hmem := hclosed.csInf_mem hne hbdd
  obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hτ0 (hg.mono Icc_subset_Ici_self)
    ⟨h0, hmem.2⟩
  have : sInf A ≤ t' := csInf_le hbdd ⟨ht'.1, hgt'.ge⟩
  have heq : t' = sInf A := le_antisymm ht'.2 this
  exact ⟨hτ0, heq ▸ hgt', hlt⟩

lemma monotoneOn_of_hasDerivAt' {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hpos : ∀ t ∈ Ioo a b, 0 ≤ φ' t) :
    MonotoneOn φ (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hpos)

lemma antitoneOn_of_hasDerivAt' {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hneg : ∀ t ∈ Ioo a b, φ' t ≤ 0) :
    AntitoneOn φ (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hneg)

/-- **Lemma 6 (nonlinear phase)**, paper §4.1.  Hypotheses as in the paper: `i ∉ S`,
`s_i < ∞` (here: `u_i` reaches `η` at some time), `0 < η < θ < 1`, `c = c_θ` (any `c > 0` with
`c u ≤ f(u)` on `(0,θ]`, in particular the paper's `c_θ`, see `cθ_le`), and `γ δ_i ≤ c/2`.
Conclusions: `u_i(s_i) = η`, `τ_i < ∞` with `u_i(τ_i) = θ`, `s_i ≤ τ_i`, `u_i` strictly increasing
on `[s_i, τ_i]`, and `|τ_i − s_i − h(θ) + h(η)| ≤ 2γδ_i/(c² η)`.
The proof follows the paper, but instead of the substitution `∫ dt/u_i = ∫ du/(u u′)` it uses that
`φ ± C/u_i` (with `φ = h(u_i) − t`, `C = 2γδ_i/c²`) is monotone, which is the same estimate. -/
theorem lemma6 (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) {i : V} (hi : i ∉ Sd.S)
    {η θ c : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1)
    (hc : 0 < c) (hcf : ∀ v ∈ Ioc 0 θ, c * v ≤ R.f v) (hγc : γ * G.deg i ≤ c / 2)
    (hreach : ∃ t, 0 ≤ t ∧ η ≤ u t i) :
    u (firstTime η u i) i = η ∧ (∃ t, 0 ≤ t ∧ θ ≤ u t i) ∧ u (hitTime θ u i) i = θ ∧
      firstTime η u i ≤ hitTime θ u i ∧
      StrictMonoOn (fun t => u t i) (Icc (firstTime η u i) (hitTime θ u i)) ∧
      |hitTime θ u i - firstTime η u i - hfun R θ + hfun R η| ≤
        2 * γ * G.deg i / (c ^ 2 * η) := by
  set g : ℝ → ℝ := fun t => u t i with hgdef
  set p : ℝ → ℝ := fun t => γ * ∑ j, G.w i j * (u t j - u t i) + R.f (u t i) with hpdef
  have hbox := sol_mem_Icc G R Sd hγ hu
  have hdeg : 0 ≤ G.deg i := Finset.sum_nonneg fun j _ => G.nonneg i j
  have hg : ContinuousOn g (Ici 0) := hu.continuousOn_comp i
  have hg0 : g 0 = 0 := by simp only [hgdef, hu.1]; exact Sd.zero i hi
  have gderiv : ∀ t, 0 < t → HasDerivAt g (p t) t := fun t ht =>
    (hu.hasDerivWithinAt_comp i ht.le).hasDerivAt (Ici_mem_nhds ht)
  -- `|p − f(u_i)| ≤ γ δ_i`
  have hpr : ∀ t, 0 ≤ t → |p t - R.f (g t)| ≤ γ * G.deg i := by
    intro t ht
    simp only [hpdef, hgdef, add_sub_cancel_right, abs_mul, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left (coupling_abs_le G (hbox t ht) i) hγ.le
  -- `p ≥ (c/2) u_i` while `u_i ≤ θ`
  have hplow : ∀ t, 0 ≤ t → g t ≤ θ → c / 2 * g t ≤ p t := by
    intro t ht hθt
    have hg0' : 0 ≤ g t := (hbox t ht i).1
    have h1 := coupling_ge G (fun j => (hbox t ht j).1) i
    have h2 : c * g t ≤ R.f (g t) := by
      rcases eq_or_lt_of_le hg0' with h | h
      · rw [← h, R.f_zero, mul_zero]
      · exact hcf _ ⟨h, hθt⟩
    have h3 : γ * G.deg i * g t ≤ c / 2 * g t := mul_le_mul_of_nonneg_right hγc hg0'
    have h4 : γ * (-(G.deg i * u t i)) ≤ γ * ∑ j, G.w i j * (u t j - u t i) :=
      mul_le_mul_of_nonneg_left h1 hγ.le
    simp only [hpdef, hgdef] at h2 h3 ⊢
    nlinarith
  -- the first time `s` at level `η`
  obtain ⟨hs0, hgs, hbefore⟩ := hit_spec hg (θ := η) (by rw [hg0]; exact hη.le) hreach
  set s := firstTime η u i with hsdef
  have hsdef' : s = sInf {t | 0 ≤ t ∧ η ≤ g t} := rfl
  rw [← hsdef'] at hs0 hgs hbefore
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h, hg0] at hgs; linarith
    · exact h
  -- monotonicity while below `θ`
  have hmono : ∀ b, (∀ t ∈ Icc s b, g t ≤ θ) → MonotoneOn g (Icc s b) := by
    intro b hb
    refine monotoneOn_of_hasDerivAt' (φ' := p) (fun t ht => gderiv t (hspos.trans_le ht.1))
      fun t ht => ?_
    have := hplow t (hs0.trans ht.1.le) (hb t (Ioo_subset_Icc_self ht))
    nlinarith [(hbox t (hs0.trans ht.1.le) i).1]
  -- `u_i` reaches `θ`
  have hreachθ : ∃ t, 0 ≤ t ∧ θ ≤ g t := by
    by_contra hno
    push Not at hno
    set b := s + 2 * θ / (c * η)
    have hb : s ≤ b := le_add_of_nonneg_right (div_nonneg (by linarith) (mul_pos hc hη).le)
    have hgeη : ∀ t ∈ Icc s b, η ≤ g t := fun t ht => by
      have := hmono b (fun r hr => (hno r (hs0.trans hr.1)).le) ⟨le_rfl, hb⟩ ht ht.1
      rwa [hgs] at this
    have hψ := monotoneOn_of_hasDerivAt' (a := s) (b := b) (φ := fun t => g t - c / 2 * η * t)
      (φ' := fun t => p t - c / 2 * η)
      (fun t ht => (gderiv t (hspos.trans_le ht.1)).sub (by
        simpa using (hasDerivAt_id t).const_mul (c / 2 * η)))
      (fun t ht => by
        have h1 := hplow t (hs0.trans ht.1.le) (hno t (hs0.trans ht.1.le)).le
        have h2 := hgeη t (Ioo_subset_Icc_self ht)
        have h3 : c / 2 * η ≤ c / 2 * g t := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith)
      ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
    simp only [hgs] at hψ
    have hgb := hno b (hs0.trans hb)
    have : c / 2 * η * b = c / 2 * η * s + θ := by
      simp only [b]; field_simp
    linarith
  -- the hitting time `τ` of `θ`
  obtain ⟨hτ0, hgτ, hbeforeτ⟩ := hit_spec hg (θ := θ) (by rw [hg0]; linarith) hreachθ
  have hτdef : hitTime θ u i = sInf {t | 0 ≤ t ∧ θ ≤ g t} := rfl
  rw [← hτdef] at hτ0 hgτ hbeforeτ
  set τ := hitTime θ u i
  have hsτ : s ≤ τ := by
    refine csInf_le_csInf ⟨0, fun t ht => ht.1⟩ hreachθ fun t ht => ⟨ht.1, hηθ.le.trans ht.2⟩
  have hleθ : ∀ t ∈ Icc s τ, g t ≤ θ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hgτ]
    · exact (hbeforeτ t (hs0.trans ht.1) h).le
  have hmonoτ := hmono τ hleθ
  have hgeη : ∀ t ∈ Icc s τ, η ≤ g t := fun t ht => by
    have := hmonoτ ⟨le_rfl, hsτ⟩ ht ht.1; rwa [hgs] at this
  have hgpos : ∀ t ∈ Icc s τ, 0 < g t := fun t ht => hη.trans_le (hgeη t ht)
  have hglt1 : ∀ t ∈ Icc s τ, g t < 1 := fun t ht => (hleθ t ht).trans_lt hθ1
  have hpderiv : ∀ t ∈ Ioo s τ, 0 < p t := fun t ht => by
    have h1 := hplow t (hs0.trans ht.1.le) (hleθ t (Ioo_subset_Icc_self ht))
    have h2 := hgpos t (Ioo_subset_Icc_self ht)
    nlinarith
  have hstrict : StrictMonoOn g (Icc s τ) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s τ)
      (fun t ht => (gderiv t (hspos.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (gderiv t (hspos.trans_le (interior_subset ht).1)).hasDerivWithinAt)
      (by rw [interior_Icc]; exact hpderiv)
  -- the estimate
  set C := 2 * γ * G.deg i / c ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hD : ∀ t ∈ Icc s τ, HasDerivAt (fun t => hfun R (g t) - t)
      (1 / R.f (g t) * p t - 1) t := fun t ht =>
    ((hasDerivAt_hfun R ⟨hgpos t ht, hglt1 t ht⟩).comp t (gderiv t (hspos.trans_le ht.1))).sub
      (hasDerivAt_id t)
  have hI : ∀ t ∈ Icc s τ, HasDerivAt (fun t => (g t)⁻¹) (-p t / g t ^ 2) t := fun t ht =>
    (gderiv t (hspos.trans_le ht.1)).inv (hgpos t ht).ne'
  -- pointwise inequalities `|φ′| ≤ C (c/2)/u_i ≤ C p/u_i²`
  have hkey : ∀ t ∈ Ioo s τ, |1 / R.f (g t) * p t - 1| ≤ C * (p t / g t ^ 2) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hgt := hgpos t ht'
    have hcg : c * g t ≤ R.f (g t) := hcf _ ⟨hgt, hleθ t ht'⟩
    have hf : 0 < R.f (g t) := lt_of_lt_of_le (mul_pos hc hgt) hcg
    have hr := hpr t (hs0.trans ht'.1)
    have hpl := hplow t (hs0.trans ht'.1) (hleθ t ht')
    have e1 : 1 / R.f (g t) * p t - 1 = (p t - R.f (g t)) / R.f (g t) := by
      field_simp
    rw [e1, abs_div, abs_of_pos hf]
    have h1 : |p t - R.f (g t)| / R.f (g t) ≤ γ * G.deg i / (c * g t) := by
      rw [div_le_div_iff₀ hf (mul_pos hc hgt)]
      have := mul_le_mul hr hcg (by positivity) (by positivity)
      linarith [this]
    have h2 : γ * G.deg i / (c * g t) ≤ C * (p t / g t ^ 2) := by
      rw [hC, div_mul_div_comm, div_le_div_iff₀ (mul_pos hc hgt) (by positivity)]
      have h3 : 0 ≤ γ * G.deg i := mul_nonneg hγ.le hdeg
      have h4 : γ * G.deg i * (c / 2 * g t) ≤ γ * G.deg i * p t := mul_le_mul_of_nonneg_left hpl h3
      have : γ * G.deg i * (c ^ 2 * g t ^ 2) = 2 * (γ * G.deg i * (c / 2 * g t)) * (c * g t) := by
        ring
      rw [this]
      have h5 : 2 * (γ * G.deg i * (c / 2 * g t)) * (c * g t) ≤ 2 * (γ * G.deg i * p t) * (c * g t) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact h1.trans h2
  have hplus := antitoneOn_of_hasDerivAt' (a := s) (b := τ)
    (φ := fun t => (hfun R (g t) - t) + C * (g t)⁻¹)
    (φ' := fun t => (1 / R.f (g t) * p t - 1) + C * (-p t / g t ^ 2))
    (fun t ht => (hD t ht).add ((hI t ht).const_mul C))
    (fun t ht => by
      have := hkey t ht
      have h' : C * (-p t / g t ^ 2) = -(C * (p t / g t ^ 2)) := by ring
      rw [h']; linarith [le_abs_self (1 / R.f (g t) * p t - 1)])
    ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hsτ
  have hminus := monotoneOn_of_hasDerivAt' (a := s) (b := τ)
    (φ := fun t => (hfun R (g t) - t) - C * (g t)⁻¹)
    (φ' := fun t => (1 / R.f (g t) * p t - 1) - C * (-p t / g t ^ 2))
    (fun t ht => (hD t ht).sub ((hI t ht).const_mul C))
    (fun t ht => by
      have := hkey t ht
      have h' : C * (-p t / g t ^ 2) = -(C * (p t / g t ^ 2)) := by ring
      rw [h']; linarith [neg_abs_le (1 / R.f (g t) * p t - 1)])
    ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hsτ
  simp only [hgs, hgτ] at hplus hminus
  refine ⟨hgs, hreachθ, hgτ, hsτ, hstrict, ?_⟩
  have hθ0 : 0 < θ := hη.trans hηθ
  have hCθ : 0 ≤ C * θ⁻¹ := mul_nonneg hC0 (inv_nonneg.mpr hθ0.le)
  have hgoal : 2 * γ * G.deg i / (c ^ 2 * η) = C * η⁻¹ := by
    rw [hC]; field_simp
  rw [hgoal, abs_le]
  constructor <;> linarith


/-- **Lemma 6 with the paper's constant `c_θ = inf_{0<u≤θ} f(u)/u`.** -/
theorem lemma6_cθ (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) {i : V} (hi : i ∉ Sd.S)
    {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθ1 : θ < 1) (hγc : γ * G.deg i ≤ cθ R θ / 2)
    (hreach : ∃ t, 0 ≤ t ∧ η ≤ u t i) :
    u (firstTime η u i) i = η ∧ (∃ t, 0 ≤ t ∧ θ ≤ u t i) ∧ u (hitTime θ u i) i = θ ∧
      firstTime η u i ≤ hitTime θ u i ∧
      StrictMonoOn (fun t => u t i) (Icc (firstTime η u i) (hitTime θ u i)) ∧
      |hitTime θ u i - firstTime η u i - hfun R θ + hfun R η| ≤
        2 * γ * G.deg i / (cθ R θ ^ 2 * η) :=
  lemma6 G R Sd hγ hu hi hη hηθ hθ1 (cθ_pos R ⟨hη.trans hηθ, hθ1⟩)
    (cθ_le R ⟨hη.trans hηθ, hθ1⟩) hγc hreach

/-! ### Global existence of solutions (non-vacuity) -/

section Existence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One Picard–Lindelöf step of fixed length `h = 1/(2(K+1))` from any starting point and starting
time, for a globally `K`-Lipschitz autonomous field. -/
lemma ode_step {F : E → E} {K : NNReal} (hF : LipschitzWith K F) (x : E) (t₀ : ℝ) :
    ∃ φ : ℝ → E, φ t₀ = x ∧ ∀ t ∈ Icc t₀ (t₀ + 1 / (2 * (K + 1))),
      HasDerivWithinAt φ (F (φ t)) (Icc t₀ (t₀ + 1 / (2 * (K + 1)))) t := by
  set h : ℝ := 1 / (2 * (K + 1)) with hhdef
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hh : 0 < h := by positivity
  have h2Kh : 2 * K * h ≤ 1 := by
    rw [hhdef, mul_one_div, div_le_one (by positivity)]; linarith
  set a : NNReal := ⟨2 * h * ‖F x‖, by positivity⟩
  set L : NNReal := ⟨‖F x‖ + K * a, by positivity⟩
  have hPL : IsPicardLindelof (fun _ => F) (tmin := t₀) (tmax := t₀ + h)
      ⟨t₀, ⟨le_rfl, by linarith⟩⟩ x a 0 L K := by
    refine IsPicardLindelof.of_time_independent (fun y hy => ?_) hF.lipschitzOnWith ?_
    · have h1 := hF.dist_le_mul y x
      rw [Metric.mem_closedBall] at hy
      have h2 : ‖F y‖ ≤ ‖F x‖ + dist (F y) (F x) := by
        rw [dist_eq_norm]
        calc ‖F y‖ = ‖F x + (F y - F x)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      show ‖F y‖ ≤ ‖F x‖ + K * (a : ℝ)
      nlinarith
    · show (‖F x‖ + K * (2 * h * ‖F x‖)) * max (t₀ + h - t₀) (t₀ - t₀) ≤ 2 * h * ‖F x‖ - 0
      rw [add_sub_cancel_left, sub_self, sub_zero, max_eq_left hh.le]
      have := norm_nonneg (F x)
      nlinarith [mul_nonneg (mul_nonneg hh.le hh.le) this]
  obtain ⟨φ, hφ0, hφ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨φ, hφ0, hφ⟩

/-- Iterated endpoints of the steps (`φ x t₀` is the step started at `x` at time `t₀`). -/
def odeIter (φ : E → ℝ → ℝ → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => φ (odeIter φ h x₀ n) (n * h) ((n + 1) * h)

/-- The glued trajectory: on `[n h, (n+1) h)` it is the `n`-th step. -/
noncomputable def odeGlue (φ : E → ℝ → ℝ → E) (h : ℝ) (x₀ : E) (t : ℝ) : E :=
  φ (odeIter φ h x₀ ⌊t / h⌋₊) (⌊t / h⌋₊ * h) t

lemma floor_div_eq {h t : ℝ} (hh : 0 < h) (n : ℕ) (h1 : n * h ≤ t) (h2 : t < (n + 1) * h) :
    ⌊t / h⌋₊ = n := by
  have h1' : (n : ℝ) ≤ t / h := (le_div_iff₀ hh).mpr h1
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h1')]
  exact ⟨h1', (div_lt_iff₀ hh).mpr h2⟩

lemma odeGlue_eq {φ : E → ℝ → ℝ → E} (hφ0 : ∀ x t₀, φ x t₀ t₀ = x) {h : ℝ} (hh : 0 < h)
    (x₀ : E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc ((n : ℝ) * h) ((n + 1) * h)) :
    odeGlue φ h x₀ t = φ (odeIter φ h x₀ n) (n * h) t := by
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · subst h2
    have hf : ⌊((n : ℝ) + 1) * h / h⌋₊ = n + 1 := by
      rw [mul_div_assoc, div_self hh.ne', mul_one]
      exact_mod_cast Nat.floor_natCast (n + 1)
    unfold odeGlue
    rw [hf]; push_cast
    rw [hφ0]
    rfl
  · unfold odeGlue
    rw [floor_div_eq hh n ht.1 h2]

lemma odeGlue_deriv {F : E → E} {φ : E → ℝ → ℝ → E} (hφ0 : ∀ x t₀, φ x t₀ t₀ = x) {h : ℝ}
    (hh : 0 < h)
    (hφ : ∀ x t₀, ∀ t ∈ Icc t₀ (t₀ + h), HasDerivWithinAt (φ x t₀) (F (φ x t₀ t)) (Icc t₀ (t₀ + h)) t)
    (x₀ : E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc ((n : ℝ) * h) ((n + 1) * h)) :
    HasDerivWithinAt (odeGlue φ h x₀) (F (odeGlue φ h x₀ t)) (Icc ((n : ℝ) * h) ((n + 1) * h)) t := by
  have he : ((n : ℝ) + 1) * h = n * h + h := by ring
  rw [he] at ht ⊢
  have h1 := hφ (odeIter φ h x₀ n) (n * h) t ht
  rw [odeGlue_eq hφ0 hh x₀ n (by rw [he]; exact ht)]
  exact h1.congr (fun r hr => odeGlue_eq hφ0 hh x₀ n (by rw [he]; exact hr))
    (odeGlue_eq hφ0 hh x₀ n (by rw [he]; exact ht))

/-- **Global existence on `[0,∞)`** for a globally Lipschitz autonomous field (the paper: "the
extended vector field of (1) is globally Lipschitz … solutions exist for all `t ≥ 0`").
Proof: glue Picard–Lindelöf solutions on `[n h, (n+1) h]` with the fixed step `h = 1/(2(K+1))`. -/
theorem exists_global_sol {F : E → E} {K : NNReal} (hF : LipschitzWith K F) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t := by
  choose φ hφ0 hφ using ode_step hF
  have hh : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
  generalize 1 / (2 * ((K : ℝ) + 1)) = h at hh hφ
  refine ⟨odeGlue φ h x₀, ?_, fun t ht => ?_⟩
  · simp [odeGlue, hφ0, odeIter]
  have hB := odeGlue_deriv hφ0 hh hφ x₀
  obtain ⟨n, htn, htn'⟩ : ∃ n : ℕ, (n : ℝ) * h ≤ t ∧ t < (n + 1) * h := by
    refine ⟨⌊t / h⌋₊, ?_, ?_⟩
    · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
    · exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
  have hmem : t ∈ Icc ((n : ℝ) * h) ((n + 1) * h) := ⟨htn, htn'.le⟩
  rcases eq_or_lt_of_le htn with heq | hlt
  · rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · -- `t = 0`
      subst hn0
      have ht0 : t = 0 := by rw [← heq]; simp
      subst ht0
      refine (hB 0 hmem).mono_of_mem_nhdsWithin ?_
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
      exact Icc_mem_nhdsGE hh
    · -- `t = n h` with `n ≥ 1`: glue the pieces `n − 1` and `n`
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      push_cast at heq hmem htn'
      have hm1 : t ∈ Icc ((m : ℝ) * h) ((m + 1) * h) := by
        constructor <;> nlinarith
      have h1 := hB m hm1
      have h2 := hB (m + 1) (by push_cast; exact hmem)
      push_cast at h2
      have h3 := h1.union h2
      have hnhds : Icc ((m : ℝ) * h) ((m + 1) * h) ∪ Icc ((m + 1) * h) ((m + 1 + 1) * h) ∈ 𝓝 t := by
        refine mem_of_superset (Ioo_mem_nhds (a := (m : ℝ) * h) (b := (m + 1 + 1) * h)
          (by nlinarith) (by nlinarith)) fun r hr => ?_
        rcases le_total r ((m + 1) * h) with hr' | hr'
        · exact Or.inl ⟨hr.1.le, hr'⟩
        · exact Or.inr ⟨hr', hr.2.le⟩
      exact (h3.hasDerivAt hnhds).hasDerivWithinAt
  · -- interior point of a piece
    exact ((hB n hmem).hasDerivAt (Icc_mem_nhds hlt htn')).hasDerivWithinAt

end Existence


/-! ### The vector fields of (1) and of the linearised model are globally Lipschitz -/

lemma coupled_lipschitz (G : Graph V) (γ : ℝ) {φ : ℝ → ℝ} {Kφ : NNReal}
    (hφ : LipschitzWith Kφ φ) :
    ∃ K : NNReal, LipschitzWith K
      (fun x : V → ℝ => fun i => γ * ∑ j, G.w i j * (x j - x i) + φ (x i)) := by
  set D : ℝ := ∑ i, G.deg i
  have hdeg : ∀ i, 0 ≤ G.deg i := fun i => Finset.sum_nonneg fun j _ => G.nonneg i j
  have hD : ∀ i, G.deg i ≤ D := fun i =>
    Finset.single_le_sum (f := fun i => G.deg i) (fun i _ => hdeg i) (Finset.mem_univ i)
  refine ⟨⟨|γ| * (2 * D) + Kφ, by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hdeg i
    positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  show dist _ _ ≤ (|γ| * (2 * D) + Kφ) * dist x y
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hDn : 0 ≤ D := Finset.sum_nonneg fun i _ => hdeg i
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hxi : ∀ j, |x j - y j| ≤ dist x y := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
  have hsum : |∑ j, G.w i j * (x j - x i) - ∑ j, G.w i j * (y j - y i)| ≤ 2 * dist x y * G.deg i := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold Graph.deg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (G.nonneg i j)]
    have : |x j - x i - (y j - y i)| ≤ 2 * dist x y := by
      have := abs_sub (x j - y j) (x i - y i)
      calc |x j - x i - (y j - y i)| = |(x j - y j) - (x i - y i)| := by ring_nf
        _ ≤ |x j - y j| + |x i - y i| := this
        _ ≤ 2 * dist x y := by linarith [hxi j, hxi i]
    nlinarith [G.nonneg i j]
  have hf := hφ.dist_le_mul (x i) (y i)
  rw [Real.dist_eq, Real.dist_eq] at hf
  rw [Real.dist_eq]
  have e : γ * ∑ j, G.w i j * (x j - x i) + φ (x i) - (γ * ∑ j, G.w i j * (y j - y i) + φ (y i)) =
      γ * (∑ j, G.w i j * (x j - x i) - ∑ j, G.w i j * (y j - y i)) + (φ (x i) - φ (y i)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h1 : |γ| * |∑ j, G.w i j * (x j - x i) - ∑ j, G.w i j * (y j - y i)| ≤
      |γ| * (2 * dist x y * D) :=
    mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left (hD i) (by positivity)))
      (abs_nonneg γ)
  have h2 : (Kφ : ℝ) * dist (x i) (y i) ≤ Kφ * dist x y :=
    mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) Kφ.coe_nonneg
  rw [Real.dist_eq] at h2
  nlinarith

/-- Global existence for (1) (any `γ`, any initial value). -/
theorem exists_sol (G : Graph V) (R : Reaction) (γ : ℝ) (x₀ : V → ℝ) :
    ∃ u : ℝ → V → ℝ, u 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (field G R γ (u t)) (Ici 0) t := by
  obtain ⟨K, hK⟩ := coupled_lipschitz G γ R.f_lip
  exact exists_global_sol (F := field G R γ) hK x₀

/-- Global existence for the linearised model. -/
theorem exists_linSol (G : Graph V) (R : Reaction) (γ : ℝ) (x₀ : V → ℝ) :
    ∃ u : ℝ → V → ℝ, u 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (linField G R γ (u t)) (Ici 0) t := by
  have hl : LipschitzWith ‖R.α‖₊ (fun x : ℝ => R.α * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
  obtain ⟨K, hK⟩ := coupled_lipschitz G γ hl
  exact exists_global_sol (F := linField G R γ) hK x₀

/-- Global existence for the scalar seed equation `U′ = f(U)`. -/
theorem exists_scalarSol (R : Reaction) (x₀ : ℝ) : ∃ U : ℝ → ℝ, IsScalarSol R x₀ U :=
  exists_global_sol R.f_lip x₀

/-- **Non-vacuity of Theorems 1 and 2**: for every graph, reaction and admissible seed data there
are scalar seed solutions `U s` (`s ∈ S`), a family `u γ` of solutions of (1) for all `γ > 0`, and a
family `ul γ` of solutions of the linearised model, i.e. all objects that the hypotheses
`hU`, `hu` of `theorem1` and `hul` of `theorem2` (PLAN.md) quantify over exist. -/
theorem exists_seeds_and_sols (G : Graph V) (R : Reaction) (Sd : Seeds V) :
    ∃ (U : V → ℝ → ℝ) (u : ℝ → ℝ → V → ℝ) (ul : ℝ → ℝ → V → ℝ),
      (∀ s ∈ Sd.S, IsScalarSol R (Sd.χ s) (U s)) ∧
      (∀ γ, 0 < γ → IsSol G R γ Sd.χ (u γ)) ∧
      (∀ γ, 0 < γ → IsLinSol G R γ Sd.χ (ul γ)) := by
  choose U hU using fun s => exists_scalarSol R (Sd.χ s)
  choose u hu using fun γ => exists_sol G R γ Sd.χ
  choose ul hul using fun γ => exists_linSol G R γ Sd.χ
  exact ⟨U, u, ul, fun s _ => hU s, fun γ _ => hu γ, fun γ _ => hul γ⟩

end FTD.Net
