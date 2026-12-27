/-
  Paper 1 ("Arrival times of misfolded-protein spread on brain networks"), §4.1:
  Lemma 1 (in the `E/Z/drive` notation of `FTD.Model`), Lemmas 2, 3 and 4.

  Work package W2.  Hypotheses taken explicitly (all are available in the paper at this point):
  * `hsol : IsSol G R γ Sd.χ u`, `hγ : 0 < γ` — the model (1) with `γ > 0` (§1.2);
  * `hbox : ∀ t ≥ 0, ∀ i, u t i ∈ Icc 0 1` — positive invariance of `[0,1]^V` (§4.1, first
    paragraph; proved by another work package);
  * a constant `K` with `α ≤ K` and `|f x − α x| ≤ K x²` on `[0,1]` — the constant `K` of §2
    ("Notation from f"), which the paper takes as `½ Lip(f')`; we allow any such `K`
    (the paper's `K` is one of them, so this is a generalisation, not a restriction);
  * Lemma 3: `hunreach` — regions with `d = ∞` have `u ≡ 0` (§4.1, proved by another package);
  * Lemma 4, ratio form only: `hposu` — `u_j(t) > 0` for `t > 0` when `d(j) < ∞` (§4.1).

  Formalisation choices.
  * `e` is `Real.exp 1`; `c_* = e K / α`; `δ̄ = max 1 (⨆ i, δ_i)`; `b = 4 c_* δ̄`, `M_k = b^k`,
    `ε₀ = 1/(2b)` exactly as in the paper.
  * Lemma 2(b): the paper writes `X(t) < e ρ_i(t)/α`.  This strict inequality is false when
    `ρ_i(t) = 0` (e.g. `t = 0`, where `X = 0 = eρ/α`).  We prove `X(r) ≤ eρ_i(t)/α` for all
    `r ∈ [0,t]`, and the strict inequality whenever `ρ_i(t) > 0`.  Nothing later uses the strict form.
  * Lemma 3: the proof does not need `D` or the geometric series: every in-neighbour `j` of `i`
    has `Z_j(t) ≤ (1+t) (bγ(1+t))^{k-1}`, which gives `u_i ≤ ¼ b^k γ^k (1+t)^k e^{αt}`.
    The continuity ("t*") argument is done with `sInf` of the set of bad times.
  * Lemma 4: `s_i = inf{t ≥ 0 : u_i(t) ≥ η}` is `+∞` in the paper when `u_i` never reaches `η`,
    whereas `firstTime` (= `sInf`) is `0` on the empty set.  So "t ≤ s_i" is formalised as
    `∀ r ∈ [0,t), u r i < η`, which is equivalent to `t ≤ s_i` in the extended reals
    (see `before_iff_le_firstTime` for the case that `η` is reached).  "s_i < t" is formalised as
    `∃ r ∈ [0,t), η ≤ u r i` (and then `firstTime η u i < t`), "s_i > t" as
    `∀ r ∈ [0,t], u r i < η` (and then `t < firstTime η u i` when `η` is reached).
  * Lemma 4(b) is proved in the multiplicative form `(1 − C₁(η+γT)) a_i ≤ E_i ≤ (1 + C₁η) a_i`
    (no hypothesis needed), and in the paper's ratio form using `a_i(t) > 0` (from `hposu`).
  * Internally we work with the continuous extension `uext u t = u (max t 0)`, which is again a
    solution and agrees with `u` on `[0,∞)`; all statements are about `u` on `t ≥ 0`.
-/
import FTD.Model
import FTD.ArrivalTimes

open Real Filter Topology MeasureTheory Set

set_option linter.unusedSectionVars false

namespace FTD.Net.LP

open FTD.Net

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Generalities -/

section general

variable {G : Graph V} {R : Reaction} {γ : ℝ} {χ : V → ℝ} {u : ℝ → V → ℝ}

lemma alpha_pos (R : Reaction) : 0 < R.α := R.α_pos

lemma f_cont (R : Reaction) : Continuous R.f := R.f_lip.continuous

lemma deg_nonneg (G : Graph V) (i : V) : 0 ≤ G.deg i :=
  Finset.sum_nonneg fun j _ => G.nonneg i j

lemma sol_contOn (h : IsSol G R γ χ u) : ContinuousOn u (Ici 0) :=
  fun t ht => (h.2 t ht).continuousWithinAt

lemma sol_contOn_i (h : IsSol G R γ χ u) (i : V) : ContinuousOn (fun t => u t i) (Ici 0) :=
  (continuous_apply i).comp_continuousOn (sol_contOn h)

/-- Continuous extension of a trajectory to `t < 0`. -/
def uext (u : ℝ → V → ℝ) : ℝ → V → ℝ := fun t => u (max t 0)

lemma uext_eq {t : ℝ} (ht : 0 ≤ t) : uext u t = u t := by simp [uext, max_eq_left ht]

lemma uext_continuous (h : IsSol G R γ χ u) : Continuous (uext u) :=
  (sol_contOn h).comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)

lemma sol_uext (h : IsSol G R γ χ u) : IsSol G R γ χ (uext u) := by
  refine ⟨by rw [uext_eq le_rfl]; exact h.1, fun t ht => ?_⟩
  rw [uext_eq ht]
  exact (h.2 t ht).congr (fun x hx => uext_eq hx) (uext_eq ht)

lemma integral_uext {t : ℝ} (ht : 0 ≤ t) (F : ℝ → (V → ℝ) → ℝ) :
    ∫ r in (0 : ℝ)..t, F r (uext u r) = ∫ r in (0 : ℝ)..t, F r (u r) := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le ht] at hr
  simp only [uext_eq hr.1]

lemma Ef_uext {i : V} {t : ℝ} (ht : 0 ≤ t) : Ef R (uext u) i t = Ef R u i t := by
  simp [Ef, uext_eq ht]

lemma Zf_uext {i : V} {t : ℝ} (ht : 0 ≤ t) : Zf R (uext u) i t = Zf R u i t := by
  unfold Zf Ef
  exact integral_uext ht (fun r x => exp (-R.α * r) * x i)

lemma drive_uext {i : V} {t : ℝ} (ht : 0 ≤ t) :
    drive G R γ (uext u) i t = drive G R γ u i t := by
  simp [drive, Zf_uext ht]

lemma rhof_uext {i : V} {t : ℝ} (ht : 0 ≤ t) :
    rhof G R γ (uext u) i t = rhof G R γ u i t := by
  simp [rhof, drive_uext ht]

lemma u_eq_Ef_mul (R : Reaction) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    u t i = Ef R u i t * exp (R.α * t) := by
  unfold Ef
  rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]; simp

lemma rhof_eq (G : Graph V) (R : Reaction) (γ : ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    rhof G R γ u i t = drive G R γ u i t * exp (R.α * t) := rfl

/-! Continuity for continuous trajectories. -/

lemma Ef_continuous (hc : Continuous u) (i : V) : Continuous (Ef R u i) := by
  unfold Ef; fun_prop

lemma Zf_hasDerivAt (hc : Continuous u) (i : V) (t : ℝ) :
    HasDerivAt (Zf R u i) (Ef R u i t) t :=
  ((Ef_continuous hc i).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma Zf_continuous (hc : Continuous u) (i : V) : Continuous (Zf R u i) :=
  continuous_iff_continuousAt.2 fun t => (Zf_hasDerivAt hc i t).continuousAt

lemma drive_continuous (hc : Continuous u) (i : V) : Continuous (drive G R γ u i) := by
  unfold drive
  exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (Zf_continuous hc j))

lemma rhof_continuous (hc : Continuous u) (i : V) : Continuous (rhof G R γ u i) := by
  unfold rhof
  exact (drive_continuous hc i).mul (by fun_prop)

end general

/-! ### Lemma 1 -/

section lemma1

variable {G : Graph V} {R : Reaction} {γ : ℝ} {χ : V → ℝ} {u : ℝ → V → ℝ}

/-- **Lemma 1 (exact Duhamel identity)**, in the notation of `FTD.Model`: for every region `i`
and `t ≥ 0`, `E_i(t) = E_i(0) + a_i(t) − γ δ_i Z_i(t) + ∫₀ᵗ e^{−αr} g(u_i(r)) dr`,
`g(u) = f(u) − αu`.  Only the solution property on `[0,∞)` is used. -/
theorem lemma1E (hsol : IsSol G R γ χ u) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    Ef R u i t = Ef R u i 0 + drive G R γ u i t - γ * G.deg i * Zf R u i t
      + ∫ r in (0 : ℝ)..t, exp (-R.α * r) * (R.f (u r i) - R.α * u r i) := by
  have hode : ∀ i, ∀ x ∈ Ioo 0 t, HasDerivAt (fun r => u r i)
      (γ * ∑ j, G.w i j * u x j - γ * G.deg i * u x i + R.f (u x i)) x := by
    intro i x hx
    have h1 := ((hsol.2 x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
    have h2 := hasDerivAt_pi.1 h1 i
    convert h2 using 1
    simp only [field, Graph.deg, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_assoc]
  have := FTD.Arrival.lemma1' G.w G.deg γ R.α R.f (f_cont R) (fun j r => u r j) ht
    (fun j => (sol_contOn_i hsol j).mono Icc_subset_Ici_self) hode i
  simpa [Ef, Zf, drive] using this

end lemma1

/-! ### Elementary bounds on `E, Z, a, ρ, X` -/

section bounds

variable {G : Graph V} {R : Reaction} {γ : ℝ} {χ : V → ℝ} {u : ℝ → V → ℝ}

/-- `X_i(t) = ∫₀ᵗ u_i`. -/
noncomputable def Xf (u : ℝ → V → ℝ) (i : V) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, u r i

lemma Xf_uext {i : V} {t : ℝ} (ht : 0 ≤ t) : Xf (uext u) i t = Xf u i t := by
  unfold Xf; exact integral_uext ht (fun _ x => x i)

lemma Ef_nonneg (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) {i : V} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Ef R u i t := mul_nonneg (exp_pos _).le (hbox t ht i).1

lemma Ef_le_one (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) {i : V} {t : ℝ} (ht : 0 ≤ t) :
    Ef R u i t ≤ 1 := by
  unfold Ef
  have h1 : exp (-R.α * t) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith [alpha_pos R]
  calc exp (-R.α * t) * u t i ≤ 1 * 1 :=
        mul_le_mul h1 (hbox t ht i).2 (hbox t ht i).1 zero_le_one
    _ = 1 := by ring

lemma Zf_zero (i : V) : Zf R u i 0 = 0 := by simp [Zf]
lemma drive_zero (i : V) : drive G R γ u i 0 = 0 := by simp [drive, Zf_zero]
lemma rhof_zero (i : V) : rhof G R γ u i 0 = 0 := by simp [rhof, drive_zero]
lemma Xf_zero (i : V) : Xf u i 0 = 0 := by simp [Xf]

variable (hc : Continuous u) (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1)
include hc hbox

lemma Zf_nonneg_c {i : V} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Zf R u i t :=
  intervalIntegral.integral_nonneg ht fun r hr => Ef_nonneg hbox hr.1

lemma Zf_mono_c {i : V} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Zf R u i s ≤ Zf R u i t := by
  have hi : ∀ a b, IntervalIntegrable (Ef R u i) volume a b :=
    fun a b => (Ef_continuous hc i).intervalIntegrable a b
  have : Zf R u i t - Zf R u i s = ∫ r in s..t, Ef R u i r :=
    intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)
  have h2 : 0 ≤ ∫ r in s..t, Ef R u i r :=
    intervalIntegral.integral_nonneg hst fun r hr => Ef_nonneg hbox (hs.trans hr.1)
  linarith

lemma Zf_le_c {i : V} {t : ℝ} (ht : 0 ≤ t) : Zf R u i t ≤ t := by
  have := intervalIntegral.integral_mono_on (μ := volume) ht
    ((Ef_continuous (R := R) hc i).intervalIntegrable 0 t)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 t) (fun r hr => Ef_le_one (R := R) (i := i) hbox hr.1)
  simpa [Zf] using this

omit hc in
lemma drive_nonneg_of (hγ : 0 ≤ γ) {i : V} {t : ℝ} (hZ : ∀ j, 0 ≤ Zf R u j t) :
    0 ≤ drive G R γ u i t :=
  mul_nonneg hγ (Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (hZ j))

lemma drive_nonneg_c (hγ : 0 ≤ γ) {i : V} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ drive G R γ u i t :=
  drive_nonneg_of hbox hγ fun j => Zf_nonneg_c hc hbox ht

lemma drive_mono_c (hγ : 0 ≤ γ) {i : V} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    drive G R γ u i s ≤ drive G R γ u i t :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (Zf_mono_c hc hbox hs hst) (G.nonneg i j)) hγ

lemma rhof_nonneg_c (hγ : 0 ≤ γ) {i : V} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rhof G R γ u i t :=
  mul_nonneg (drive_nonneg_c hc hbox hγ ht) (exp_pos _).le

lemma rhof_mono_c (hγ : 0 ≤ γ) {i : V} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    rhof G R γ u i s ≤ rhof G R γ u i t := by
  unfold rhof
  have h1 : exp (R.α * s) ≤ exp (R.α * t) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hst (alpha_pos R).le)
  exact mul_le_mul (drive_mono_c hc hbox hγ hs hst) h1 (exp_pos _).le
    (drive_nonneg_c hc hbox hγ (hs.trans hst))

omit hbox in
lemma Xf_hasDerivAt (i : V) (t : ℝ) : HasDerivAt (Xf u i) (u t i) t :=
  ((continuous_apply i |>.comp hc).integral_hasStrictDerivAt 0 t).hasDerivAt

omit hbox in
lemma Xf_continuous (i : V) : Continuous (Xf u i) :=
  continuous_iff_continuousAt.2 fun t => (Xf_hasDerivAt hc i t).continuousAt

lemma Xf_nonneg_c {i : V} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Xf u i t :=
  intervalIntegral.integral_nonneg ht fun r hr => (hbox r hr.1 i).1

lemma Xf_mono_c {i : V} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Xf u i s ≤ Xf u i t := by
  have hi : ∀ a b, IntervalIntegrable (fun r => u r i) volume a b :=
    fun a b => ((continuous_apply i).comp hc).intervalIntegrable a b
  have : Xf u i t - Xf u i s = ∫ r in s..t, u r i :=
    intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 s)
  have h2 : 0 ≤ ∫ r in s..t, u r i :=
    intervalIntegral.integral_nonneg hst fun r hr => (hbox r (hs.trans hr.1) i).1
  linarith

end bounds

/-! ### A Gronwall inequality with a variable coefficient and nondecreasing forcing -/

/-- If `E(r) ≤ a(r) + K ∫₀^r p E` on `[0,T]` with `p ≥ 0`, `K ≥ 0`, and `a(r) ≤ a(T)`, then
`E(T) ≤ a(T) exp(K ∫₀^T p)`. -/
lemma gronwall_var {p E a : ℝ → ℝ} {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hp : Continuous p) (hE : Continuous E) (hp0 : ∀ r ∈ Icc 0 T, 0 ≤ p r)
    (ha : ∀ r ∈ Icc 0 T, a r ≤ a T)
    (hineq : ∀ r ∈ Icc 0 T, E r ≤ a r + K * ∫ s in (0 : ℝ)..r, p s * E s) :
    E T ≤ a T * exp (K * ∫ s in (0 : ℝ)..T, p s) := by
  set X : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, p s with hXdef
  set Φ : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, p s * E s with hΦdef
  have hX : ∀ r, HasDerivAt X (p r) r := fun r => (hp.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hΦ : ∀ r, HasDerivAt Φ (p r * E r) r :=
    fun r => ((hp.mul hE).integral_hasStrictDerivAt 0 r).hasDerivAt
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun r => (hX r).continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun r => (hΦ r).continuousAt
  set Ψ : ℝ → ℝ := fun r => (K * Φ r + a T) * exp (-(K * X r)) with hΨdef
  set Ψ' : ℝ → ℝ := fun r => K * (p r * E r) * exp (-(K * X r))
      + (K * Φ r + a T) * (exp (-(K * X r)) * -(K * p r)) with hΨ'def
  have hΨ : ∀ r, HasDerivAt Ψ (Ψ' r) r := by
    intro r
    have h1 := (((hΦ r).const_mul K).add_const (a T))
    have h2 := (((hX r).const_mul K).neg).exp
    exact h1.mul h2
  have hΨ'c : Continuous Ψ' := by
    simp only [hΨ'def]
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun r _ => hΨ r) (hΨ'c.intervalIntegrable 0 T)
  have hle : ∫ r in (0 : ℝ)..T, Ψ' r ≤ 0 := by
    have := intervalIntegral.integral_mono_on (μ := volume) hT (hΨ'c.intervalIntegrable 0 T)
      ((continuous_const (y := (0 : ℝ))).intervalIntegrable (μ := volume) 0 T) (fun r hr => by
        have hfac : Ψ' r = K * p r * exp (-(K * X r)) * (E r - K * Φ r - a T) := by
          simp only [hΨ'def]; ring
        rw [hfac]
        have h1 : 0 ≤ K * p r * exp (-(K * X r)) :=
          mul_nonneg (mul_nonneg hK (hp0 r hr)) (exp_pos _).le
        have h2 : E r - K * Φ r - a T ≤ 0 := by
          have := hineq r hr; have := ha r hr; simp only [hΦdef]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2)
    simpa using this
  have hΨ0 : Ψ 0 = a T := by simp [hΨdef, hXdef, hΦdef]
  have hΨT : Ψ T ≤ a T := by linarith
  -- multiply by `exp (K X T)`
  have hkey : K * Φ T + a T ≤ a T * exp (K * X T) := by
    have hpos : 0 < exp (K * X T) := exp_pos _
    have : Ψ T * exp (K * X T) = K * Φ T + a T := by
      simp only [hΨdef]; rw [mul_assoc, ← Real.exp_add]; simp
    calc K * Φ T + a T = Ψ T * exp (K * X T) := this.symm
      _ ≤ a T * exp (K * X T) := mul_le_mul_of_nonneg_right hΨT hpos.le
  have := hineq T ⟨hT, le_rfl⟩
  simp only [hΦdef, hXdef] at hkey this ⊢
  linarith

/-! ### Lemma 2 -/

section lemma2

variable {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} {u : ℝ → V → ℝ}

/-- `c_* := e K / α`. -/
noncomputable def cstar (R : Reaction) (K : ℝ) : ℝ := exp 1 * K / R.α

/-- The pointwise bound `e^{−αs} g(u) ≤ K u (e^{−αs} u)` used for Lemma 2. -/
lemma g_upper {R : Reaction} {K x s : ℝ} (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    exp (-R.α * s) * (R.f x - R.α * x) ≤ K * (x * (exp (-R.α * s) * x)) := by
  have h1 : R.f x - R.α * x ≤ K * x ^ 2 := (le_abs_self _).trans (hg x hx)
  calc exp (-R.α * s) * (R.f x - R.α * x) ≤ exp (-R.α * s) * (K * x ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = K * (x * (exp (-R.α * s) * x)) := by ring

lemma g_lower {R : Reaction} {K x s : ℝ} (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    -(K * (x * (exp (-R.α * s) * x))) ≤ exp (-R.α * s) * (R.f x - R.α * x) := by
  have h1 : -(K * x ^ 2) ≤ R.f x - R.α * x := by
    have := neg_abs_le (R.f x - R.α * x); have := hg x hx; linarith
  calc -(K * (x * (exp (-R.α * s) * x))) = exp (-R.α * s) * (-(K * x ^ 2)) := by ring
    _ ≤ exp (-R.α * s) * (R.f x - R.α * x) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le

lemma integral_const_mul_exp {C a r : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..r, C * exp (a * s) = C * (exp (a * r) - 1) / a := by
  have hd : ∀ x ∈ uIcc 0 r, HasDerivAt (fun s => C * exp (a * s) / a) (C * exp (a * x)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul a).exp.const_mul C).div_const a
    convert this using 1
    · simp only [id]
    · simp only [id]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => C * exp (a * s)).intervalIntegrable _ _)]
  simp; ring

/-- Lemma 1 for `i ∉ S`, as an upper bound: `E_i(r) ≤ a_i(r) + K ∫₀^r u_i E_i`. -/
lemma duhamel_upper (hsol : IsSol G R γ Sd.χ u) (hγ : 0 < γ)
    (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) (hc : Continuous u) {K : ℝ}
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2) {i : V} (hi : i ∉ Sd.S)
    {r : ℝ} (hr : 0 ≤ r) :
    Ef R u i r ≤ drive G R γ u i r + K * ∫ s in (0 : ℝ)..r, u s i * Ef R u i s := by
  have h1 := lemma1E hsol i hr
  have hE0 : Ef R u i 0 = 0 := by simp [Ef, hsol.1, Sd.zero i hi]
  have hZ : 0 ≤ γ * G.deg i * Zf R u i r :=
    mul_nonneg (mul_nonneg hγ.le (deg_nonneg G i)) (Zf_nonneg_c hc hbox hr)
  have hcu : Continuous fun s => u s i := (continuous_apply i).comp hc
  have hI : ∫ s in (0 : ℝ)..r, exp (-R.α * s) * (R.f (u s i) - R.α * u s i)
      ≤ ∫ s in (0 : ℝ)..r, K * (u s i * Ef R u i s) := by
    refine intervalIntegral.integral_mono_on hr ?_ ?_ fun s hs => g_upper hg (hbox s hs.1 i)
    · have : Continuous fun s => exp (-R.α * s) * (R.f (u s i) - R.α * u s i) :=
        (by fun_prop : Continuous fun s : ℝ => exp (-R.α * s)).mul
          (((f_cont R).comp hcu).sub (continuous_const.mul hcu))
      exact this.intervalIntegrable _ _
    · exact (continuous_const.mul (hcu.mul (Ef_continuous hc i))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at hI
  linarith

variable (hsol : IsSol G R γ Sd.χ u) (hγ : 0 < γ)
  (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) {K : ℝ} (hKα : R.α ≤ K)
  (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
include hsol hγ hbox hKα hg

lemma lemma2a_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {r : ℝ} (hr : 0 ≤ r) :
    Ef R u i r ≤ drive G R γ u i r * exp (K * Xf u i r) := by
  have hK : 0 ≤ K := (alpha_pos R).le.trans hKα
  exact gronwall_var hK hr ((continuous_apply i).comp hc) (Ef_continuous hc i)
    (fun s hs => (hbox s hs.1 i).1) (fun s hs => drive_mono_c hc hbox hγ.le hs.1 hs.2)
    (fun s hs => duhamel_upper hsol hγ hbox hc hg hi hs.1)

/-- **Lemma 2(a).** For `i ∉ S` and `r ≥ 0`, `E_i(r) ≤ a_i(r) e^{K X(r)}`,
`X(r) = ∫₀^r u_i`. -/
theorem lemma2a {i : V} (hi : i ∉ Sd.S) {r : ℝ} (hr : 0 ≤ r) :
    Ef R u i r ≤ drive G R γ u i r * exp (K * ∫ s in (0 : ℝ)..r, u s i) := by
  have hbox' : ∀ t, 0 ≤ t → ∀ i, uext u t i ∈ Icc (0 : ℝ) 1 :=
    fun t ht i => by rw [uext_eq ht]; exact hbox t ht i
  have := lemma2a_c (sol_uext hsol) hγ hbox' hKα hg (uext_continuous hsol) hi hr
  rwa [Ef_uext hr, drive_uext hr, Xf_uext hr] at this

lemma lemma2b_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {t : ℝ} (ht : 0 ≤ t)
    (hρ : rhof G R γ u i t < R.α / (exp 1 * K)) :
    (∀ r ∈ Icc 0 t, Xf u i r ≤ exp 1 * rhof G R γ u i t / R.α) ∧
    (0 < rhof G R γ u i t → ∀ r ∈ Icc 0 t, Xf u i r < exp 1 * rhof G R γ u i t / R.α) ∧
    (∀ r ∈ Icc 0 t, Ef R u i r ≤ exp 1 * drive G R γ u i t) ∧
    u t i ≤ rhof G R γ u i t * exp (exp 1 * K * rhof G R γ u i t / R.α) ∧
    u t i ≤ exp 1 * rhof G R γ u i t := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  have he : 0 < exp 1 := exp_pos 1
  set ρ := rhof G R γ u i t with hρdef
  have hρ0 : 0 ≤ ρ := rhof_nonneg_c hc hbox hγ.le ht
  have hKY : exp 1 * K * ρ / R.α < 1 := by
    rw [div_lt_one hα]
    have := (lt_div_iff₀ (by positivity : 0 < exp 1 * K)).1 hρ
    linarith
  -- Step A
  have stepA : ∀ r ∈ Icc 0 t, Xf u i r ≤ ρ / R.α * exp (K * Xf u i r) := by
    intro r hr
    set C := drive G R γ u i r * exp (K * Xf u i r) with hC
    have hC0 : 0 ≤ C := mul_nonneg (drive_nonneg_c hc hbox hγ.le hr.1) (exp_pos _).le
    have h1 : Xf u i r ≤ ∫ s in (0 : ℝ)..r, C * exp (R.α * s) := by
      unfold Xf
      refine intervalIntegral.integral_mono_on hr.1
        (((continuous_apply i).comp hc).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s => C * exp (R.α * s)).intervalIntegrable _ _)
        fun s hs => ?_
      rw [u_eq_Ef_mul R u i s]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      calc Ef R u i s ≤ drive G R γ u i s * exp (K * Xf u i s) :=
            lemma2a_c hsol hγ hbox hKα hg hc hi hs.1
        _ ≤ C := mul_le_mul (drive_mono_c hc hbox hγ.le hs.1 hs.2)
            (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Xf_mono_c hc hbox hs.1 hs.2) hK.le))
            (exp_pos _).le (drive_nonneg_c hc hbox hγ.le hr.1)
    rw [integral_const_mul_exp hα] at h1
    have h2 : C * (exp (R.α * r) - 1) / R.α ≤ C * exp (R.α * r) / R.α := by
      apply div_le_div_of_nonneg_right _ hα.le
      nlinarith
    have h3 : C * exp (R.α * r) = rhof G R γ u i r * exp (K * Xf u i r) := by
      simp only [hC, rhof]; ring
    have h4 : rhof G R γ u i r ≤ ρ := rhof_mono_c hc hbox hγ.le hr.1 hr.2
    have h5 : rhof G R γ u i r * exp (K * Xf u i r) / R.α ≤ ρ / R.α * exp (K * Xf u i r) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (exp_pos _).le) hα.le
    rw [h3] at h2
    linarith
  -- Step B: strict bound when ρ > 0
  have strict : 0 < ρ → ∀ r ∈ Icc 0 t, Xf u i r < exp 1 * ρ / R.α := by
    intro hpos r hr
    by_contra hcon
    rw [not_lt] at hcon
    have hX0 : Xf u i 0 = 0 := Xf_zero i
    obtain ⟨r', hr', hXr'⟩ : exp 1 * ρ / R.α ∈ Xf u i '' Icc 0 r :=
      intermediate_value_Icc hr.1 (Xf_continuous hc i).continuousOn
        ⟨by rw [hX0]; positivity, hcon⟩
    have hA := stepA r' ⟨hr'.1, hr'.2.trans hr.2⟩
    rw [hXr'] at hA
    have hY : 0 < ρ / R.α := div_pos hpos hα
    have h6 : exp (K * (exp 1 * ρ / R.α)) < exp 1 := by
      rw [exp_lt_exp]
      calc K * (exp 1 * ρ / R.α) = exp 1 * K * ρ / R.α := by ring
        _ < 1 := hKY
    have : exp 1 * ρ / R.α = exp 1 * (ρ / R.α) := by ring
    rw [this] at hA h6
    have := mul_lt_mul_of_pos_left h6 hY
    linarith
  have nonstrict : ∀ r ∈ Icc 0 t, Xf u i r ≤ exp 1 * ρ / R.α := by
    intro r hr
    rcases hρ0.eq_or_lt with h0 | hpos
    · have := stepA r hr
      rw [← h0] at this ⊢
      simpa using this
    · exact (strict hpos r hr).le
  have hexpb : exp (K * (exp 1 * ρ / R.α)) ≤ exp 1 := by
    rw [exp_le_exp]
    calc K * (exp 1 * ρ / R.α) = exp 1 * K * ρ / R.α := by ring
      _ ≤ 1 := hKY.le
  have hEbound : ∀ r ∈ Icc 0 t, Ef R u i r ≤ exp 1 * drive G R γ u i t := by
    intro r hr
    have hdt : 0 ≤ drive G R γ u i t := drive_nonneg_c hc hbox hγ.le ht
    calc Ef R u i r ≤ drive G R γ u i r * exp (K * Xf u i r) :=
          lemma2a_c hsol hγ hbox hKα hg hc hi hr.1
      _ ≤ drive G R γ u i t * exp (K * (exp 1 * ρ / R.α)) :=
          mul_le_mul (drive_mono_c hc hbox hγ.le hr.1 hr.2)
            (exp_le_exp.2 (mul_le_mul_of_nonneg_left (nonstrict r hr) hK.le))
            (exp_pos _).le hdt
      _ ≤ drive G R γ u i t * exp 1 := mul_le_mul_of_nonneg_left hexpb hdt
      _ = exp 1 * drive G R γ u i t := by ring
  have hu3 : u t i ≤ ρ * exp (exp 1 * K * ρ / R.α) := by
    rw [u_eq_Ef_mul R u i t]
    have hE := lemma2a_c hsol hγ hbox hKα hg hc hi ht
    calc Ef R u i t * exp (R.α * t)
        ≤ drive G R γ u i t * exp (K * Xf u i t) * exp (R.α * t) :=
          mul_le_mul_of_nonneg_right hE (exp_pos _).le
      _ = ρ * exp (K * Xf u i t) := by simp only [hρdef, rhof]; ring
      _ ≤ ρ * exp (exp 1 * K * ρ / R.α) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hρ0
          have := mul_le_mul_of_nonneg_left (nonstrict t ⟨ht, le_rfl⟩) hK.le
          calc K * Xf u i t ≤ K * (exp 1 * ρ / R.α) := this
            _ = exp 1 * K * ρ / R.α := by ring
  refine ⟨nonstrict, strict, hEbound, hu3, ?_⟩
  calc u t i ≤ ρ * exp (exp 1 * K * ρ / R.α) := hu3
    _ ≤ ρ * exp 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hρ0
        calc exp (exp 1 * K * ρ / R.α) = exp (K * (exp 1 * ρ / R.α)) := by ring_nf
          _ ≤ exp 1 := hexpb
    _ = exp 1 * ρ := by ring

lemma lemma2c_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {t : ℝ} (ht : 0 ≤ t) :
    u t i ≤ cstar R K * rhof G R γ u i t := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  have hρ0 : 0 ≤ rhof G R γ u i t := rhof_nonneg_c hc hbox hγ.le ht
  by_cases hρ : rhof G R γ u i t < R.α / (exp 1 * K)
  · have h1 := (lemma2b_c hsol hγ hbox hKα hg hc hi ht hρ).2.2.2.2
    have h2 : exp 1 ≤ cstar R K := by
      unfold cstar
      rw [le_div_iff₀ hα]
      exact mul_le_mul_of_nonneg_left hKα (exp_pos 1).le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hρ0)
  · rw [not_lt] at hρ
    have h1 : 1 ≤ cstar R K * rhof G R γ u i t := by
      unfold cstar
      rw [div_le_iff₀ (by positivity)] at hρ
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
    exact (hbox t ht i).2.trans h1

/-- **Lemma 2(b).** For `i ∉ S`, `t ≥ 0` with `ρ_i(t) < α/(eK)`: `X(r) ≤ eρ_i(t)/α` on `[0,t]`
(strictly if `ρ_i(t) > 0`), `E_i(r) ≤ e a_i(t)` on `[0,t]`, and
`u_i(t) ≤ ρ_i(t) exp(eKρ_i(t)/α) ≤ e ρ_i(t)`. -/
theorem lemma2b {i : V} (hi : i ∉ Sd.S) {t : ℝ} (ht : 0 ≤ t)
    (hρ : rhof G R γ u i t < R.α / (exp 1 * K)) :
    (∀ r ∈ Icc 0 t, ∫ s in (0 : ℝ)..r, u s i ≤ exp 1 * rhof G R γ u i t / R.α) ∧
    (0 < rhof G R γ u i t →
      ∀ r ∈ Icc 0 t, ∫ s in (0 : ℝ)..r, u s i < exp 1 * rhof G R γ u i t / R.α) ∧
    (∀ r ∈ Icc 0 t, Ef R u i r ≤ exp 1 * drive G R γ u i t) ∧
    u t i ≤ rhof G R γ u i t * exp (exp 1 * K * rhof G R γ u i t / R.α) ∧
    u t i ≤ exp 1 * rhof G R γ u i t := by
  have hbox' : ∀ t, 0 ≤ t → ∀ i, uext u t i ∈ Icc (0 : ℝ) 1 :=
    fun t ht i => by rw [uext_eq ht]; exact hbox t ht i
  have h := lemma2b_c (sol_uext hsol) hγ hbox' hKα hg (uext_continuous hsol) hi ht
    (by rwa [rhof_uext ht])
  rw [rhof_uext ht, drive_uext ht, uext_eq ht] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun r hr => ?_, fun hp r hr => ?_, fun r hr => ?_, h4, h5⟩
  · have := h1 r hr; rwa [Xf_uext hr.1] at this
  · have := h2 hp r hr; rwa [Xf_uext hr.1] at this
  · have := h3 r hr; rwa [Ef_uext hr.1] at this

/-- **Lemma 2(c).** For `i ∉ S` and all `t ≥ 0`, `u_i(t) ≤ c_* ρ_i(t)` with `c_* = eK/α`. -/
theorem lemma2c {i : V} (hi : i ∉ Sd.S) {t : ℝ} (ht : 0 ≤ t) :
    u t i ≤ cstar R K * rhof G R γ u i t := by
  have hbox' : ∀ t, 0 ≤ t → ∀ i, uext u t i ∈ Icc (0 : ℝ) 1 :=
    fun t ht i => by rw [uext_eq ht]; exact hbox t ht i
  have h := lemma2c_c (sol_uext hsol) hγ hbox' hKα hg (uext_continuous hsol) hi ht
  rwa [rhof_uext ht, uext_eq ht] at h

end lemma2

/-! ### Hop distance: combinatorial facts -/

section comb

variable (G : Graph V) (S : Finset V)

lemma matpow_nonneg (k : ℕ) (a c : V) : 0 ≤ (G.mat ^ k) a c := by
  induction k generalizing a c with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by simp [Graph.mat, G.nonneg]) (ih j c)

variable {G S}

lemma reach_succ {k : ℕ} {i j : V} (h : Reach G S k j) (hw : 0 < G.w i j) :
    Reach G S (k + 1) i := by
  obtain ⟨s, hs, hpos⟩ := h
  refine ⟨s, hs, ?_⟩
  rw [pow_succ', Matrix.mul_apply]
  calc 0 < G.mat i j * (G.mat ^ k) j s := mul_pos (by simpa [Graph.mat] using hw) hpos
    _ ≤ ∑ l, G.mat i l * (G.mat ^ k) l s :=
        Finset.single_le_sum (f := fun l => G.mat i l * (G.mat ^ k) l s)
          (fun l _ => mul_nonneg (by simp [Graph.mat, G.nonneg]) (matpow_nonneg G k l s))
          (Finset.mem_univ j)

lemma hop_spec {i : V} (h : ∃ k, Reach G S k i) : Reach G S (hop G S i) i := by
  classical
  unfold hop; rw [dif_pos h]; exact Nat.find_spec h

lemma hop_le {k : ℕ} {i : V} (h : Reach G S k i) : hop G S i ≤ k := by
  classical
  unfold hop; rw [dif_pos ⟨k, h⟩]; exact Nat.find_min' _ h

lemma reach_zero_of_mem {s : V} (hs : s ∈ S) : Reach G S 0 s :=
  ⟨s, hs, by simp⟩

/-- If `j` is reachable and `w_ij > 0`, then `i` is reachable and `d(i) ≤ d(j) + 1`
(so every reachable in-neighbour `j` of `i` has `d(j) ≥ d(i) − 1`). -/
lemma hop_pred {i j : V} (hj : ∃ k, Reach G S k j) (hw : 0 < G.w i j) :
    (∃ k, Reach G S k i) ∧ hop G S i ≤ hop G S j + 1 :=
  ⟨⟨_, reach_succ (hop_spec hj) hw⟩, hop_le (reach_succ (hop_spec hj) hw)⟩

lemma not_mem_of_hop_pos {i : V} (h1 : 1 ≤ hop G S i) : i ∉ S := by
  intro hi
  have := hop_le (reach_zero_of_mem (G := G) hi)
  omega

/-- A region with `1 ≤ d(i) < ∞` has an in-neighbour `j` (`w_ij > 0`) at hop distance `d(i)−1`. -/
lemma exists_pred {i : V} (hr : ∃ k, Reach G S k i) (h1 : 1 ≤ hop G S i) :
    ∃ j, 0 < G.w i j ∧ Reach G S (hop G S i - 1) j := by
  obtain ⟨s, hs, hpos⟩ := hop_spec hr
  obtain ⟨m, hm⟩ : ∃ m, hop G S i = m + 1 := ⟨hop G S i - 1, by omega⟩
  rw [hm, pow_succ', Matrix.mul_apply] at hpos
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := fun l => G.mat i l * (G.mat ^ m) l s) (by simpa using hpos)
  have ha : 0 ≤ G.mat i j := by simp [Graph.mat, G.nonneg]
  have hb := matpow_nonneg G m j s
  have hane : G.mat i j ≠ 0 := by intro h; rw [h, zero_mul] at hj; exact lt_irrefl _ hj
  have hbne : (G.mat ^ m) j s ≠ 0 := by intro h; rw [h, mul_zero] at hj; exact lt_irrefl _ hj
  refine ⟨j, by simpa [Graph.mat] using lt_of_le_of_ne ha (Ne.symm hane), s, hs, ?_⟩
  rw [hm, Nat.add_sub_cancel]
  exact lt_of_le_of_ne hb (Ne.symm hbne)

end comb

/-! ### Lemma 3 -/

/-- `δ̄ := max(1, max_i δ_i)`. -/
noncomputable def dbar (G : Graph V) : ℝ := max 1 (⨆ i, G.deg i)

lemma deg_le_dbar (G : Graph V) (i : V) : G.deg i ≤ dbar G :=
  le_max_of_le_right (le_ciSup (Set.finite_range _).bddAbove i)

lemma one_le_dbar (G : Graph V) : 1 ≤ dbar G := le_max_left _ _

/-- `b := 4 c_* δ̄`; the paper's constants are `M_k = b^k`, `ε₀ = 1/(2b)`. -/
noncomputable def bconst (G : Graph V) (R : Reaction) (K : ℝ) : ℝ := 4 * cstar R K * dbar G

/-- `1 ≤ d(i) < ∞`. -/
def ReachPos (G : Graph V) (S : Finset V) (i : V) : Prop := (∃ k, Reach G S k i) ∧ 1 ≤ hop G S i

/-- The bound `(bγ(1+r))^k e^{αr} = M_k γ^k (1+r)^k e^{αr}`. -/
noncomputable def Bnd (R : Reaction) (b γ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (b * γ * (1 + r)) ^ k * exp (R.α * r)

section lemma3

variable {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} {u : ℝ → V → ℝ}

lemma cstar_pos {K : ℝ} (hKα : R.α ≤ K) : 0 < cstar R K := by
  have hα := alpha_pos R
  unfold cstar; have := hα.trans_le hKα; positivity

lemma bconst_pos {K : ℝ} (hKα : R.α ≤ K) : 0 < bconst G R K := by
  unfold bconst; have := cstar_pos hKα; have := one_le_dbar G; positivity

variable (hsol : IsSol G R γ Sd.χ u) (hγ : 0 < γ)
  (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) {K : ℝ} (hKα : R.α ≤ K)
  (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
  (hunreach : ∀ j, (¬ ∃ k, Reach G Sd.S k j) → ∀ t, 0 ≤ t → u t j = 0)
include hsol hγ hbox hKα hg hunreach

lemma lemma3_improve_c (hc : Continuous u) {t : ℝ} (ht : 0 ≤ t)
    (hε : γ * (1 + t) ≤ 1 / (2 * bconst G R K))
    (hP : ∀ r ∈ Icc 0 t, ∀ j, ReachPos G Sd.S j →
      u r j ≤ Bnd R (bconst G R K) γ (hop G Sd.S j) r) :
    ∀ i, ReachPos G Sd.S i → u t i ≤ 1 / 4 * Bnd R (bconst G R K) γ (hop G Sd.S i) t := by
  intro i hi
  set b := bconst G R K with hbdef
  have hb : 0 < b := bconst_pos hKα
  set x := b * γ * (1 + t) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have : x ≤ 1 / 2 := by
      calc x = b * (γ * (1 + t)) := by ring
        _ ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_left hε hb.le
        _ = 1 / 2 := by field_simp
    linarith
  set k := hop G Sd.S i with hkdef
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hi.2; omega⟩
  have hiS : i ∉ Sd.S := not_mem_of_hop_pos hi.2
  -- bound on each term
  have claim : ∀ j, G.w i j * Zf R u j t ≤ G.w i j * ((1 + t) * x ^ m) := by
    intro j
    rcases (G.nonneg i j).eq_or_lt with hw | hw
    · rw [← hw]; simp
    refine mul_le_mul_of_nonneg_left ?_ (G.nonneg i j)
    by_cases hj : ∃ k, Reach G Sd.S k j
    · set ℓ := hop G Sd.S j with hℓ
      have hkl : m ≤ ℓ := by have := (hop_pred hj hw).2; omega
      have hpt : ∀ r ∈ Icc 0 t, Ef R u j r ≤ x ^ m := by
        intro r hr
        have h1 : Ef R u j r ≤ x ^ ℓ := by
          rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
          · rw [h0, pow_zero]; exact Ef_le_one hbox hr.1
          · have hPj := hP r hr j ⟨hj, hpos⟩
            have hbr : b * γ * (1 + r) ≤ x := by
              have := hr.2; simp only [hxdef]; gcongr
            calc Ef R u j r = exp (-R.α * r) * u r j := rfl
              _ ≤ exp (-R.α * r) * Bnd R b γ ℓ r :=
                  mul_le_mul_of_nonneg_left hPj (exp_pos _).le
              _ = (b * γ * (1 + r)) ^ ℓ := by
                  unfold Bnd
                  rw [mul_comm ((b * γ * (1 + r)) ^ ℓ), ← mul_assoc, ← Real.exp_add]; simp
              _ ≤ x ^ ℓ := pow_le_pow_left₀ (by have := hr.1; positivity) hbr ℓ
        exact h1.trans (pow_le_pow_of_le_one hx0 hx1 hkl)
      have hZ : Zf R u j t ≤ t * x ^ m := by
        have := intervalIntegral.integral_mono_on (μ := volume) ht
          ((Ef_continuous (R := R) hc j).intervalIntegrable 0 t)
          ((continuous_const (y := x ^ m)).intervalIntegrable (μ := volume) 0 t) hpt
        simpa [Zf] using this
      nlinarith [pow_nonneg hx0 m]
    · have hZ0 : Zf R u j t = 0 := by
        unfold Zf
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => by
          rw [uIcc_of_le ht] at hr
          simp [Ef, hunreach j hj r hr.1])]
        simp
      rw [hZ0]; positivity
  have hsum : ∑ j, G.w i j * Zf R u j t ≤ dbar G * ((1 + t) * x ^ m) := by
    calc ∑ j, G.w i j * Zf R u j t ≤ ∑ j, G.w i j * ((1 + t) * x ^ m) :=
          Finset.sum_le_sum fun j _ => claim j
      _ = G.deg i * ((1 + t) * x ^ m) := by rw [← Finset.sum_mul]; rfl
      _ ≤ dbar G * ((1 + t) * x ^ m) :=
          mul_le_mul_of_nonneg_right (deg_le_dbar G i) (by positivity)
  have hρ : rhof G R γ u i t ≤ γ * (dbar G * ((1 + t) * x ^ m)) * exp (R.α * t) := by
    unfold rhof drive
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hγ.le) (exp_pos _).le
  have h2c := lemma2c_c hsol hγ hbox hKα hg hc hiS ht
  calc u t i ≤ cstar R K * rhof G R γ u i t := h2c
    _ ≤ cstar R K * (γ * (dbar G * ((1 + t) * x ^ m)) * exp (R.α * t)) :=
        mul_le_mul_of_nonneg_left hρ (cstar_pos hKα).le
    _ = 1 / 4 * Bnd R b γ k t := by
        rw [hm]; unfold Bnd; simp only [hbdef, hxdef, bconst]; ring

lemma lemma3_c (hc : Continuous u) {T' : ℝ} (hT' : 0 ≤ T')
    (hε : γ * (1 + T') ≤ 1 / (2 * bconst G R K)) :
    ∀ t ∈ Icc 0 T', ∀ i, ReachPos G Sd.S i →
      u t i ≤ Bnd R (bconst G R K) γ (hop G Sd.S i) t := by
  set b := bconst G R K with hbdef
  have hb : 0 < b := bconst_pos hKα
  set I := ReachPos G Sd.S
  set B := fun i r => Bnd R b γ (hop G Sd.S i) r with hBdef
  have hBc : ∀ i, Continuous (B i) := fun i => by simp only [hBdef, Bnd]; fun_prop
  have hBpos : ∀ i r, 0 ≤ r → 0 < B i r := fun i r hr => by
    simp only [hBdef, Bnd]; positivity
  have hεr : ∀ r ∈ Icc 0 T', γ * (1 + r) ≤ 1 / (2 * b) := fun r hr =>
    le_trans (by nlinarith [hr.2]) hε
  have hcu : ∀ i, Continuous fun r => u r i := fun i => (continuous_apply i).comp hc
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, i₀, hi₀, hbad₀⟩ := hcon
  set Q := {t | t ∈ Icc 0 T' ∧ ∃ i, I i ∧ B i t < u t i} with hQdef
  have hQne : Q.Nonempty := ⟨t₀, ht₀, i₀, hi₀, hbad₀⟩
  have hQbdd : BddBelow Q := ⟨0, fun q hq => hq.1.1⟩
  set s := sInf Q with hsdef
  have hs0 : 0 ≤ s := le_csInf hQne fun q hq => hq.1.1
  have hsT : s ≤ T' := by
    obtain ⟨q, hq⟩ := hQne
    exact (csInf_le hQbdd hq).trans hq.1.2
  have h1 : ∀ r ∈ Ico 0 s, ∀ i, I i → u r i ≤ B i r := by
    intro r hr i hi
    by_contra h
    push Not at h
    exact notMem_of_lt_csInf hr.2 hQbdd ⟨⟨hr.1, hr.2.le.trans hsT⟩, i, hi, h⟩
  have hCclosed : IsClosed {r | ∀ i, I i → u r i ≤ B i r} := by
    have : {r | ∀ i, I i → u r i ≤ B i r} = ⋂ i, {r | I i → u r i ≤ B i r} := by
      ext; simp
    rw [this]
    refine isClosed_iInter fun i => ?_
    by_cases hi : I i
    · simp only [hi, true_implies]; exact isClosed_le (hcu i) (hBc i)
    · simp only [hi, false_implies, ofPred_true]; exact isClosed_univ
  have h2 : ∀ r ∈ Icc 0 s, ∀ i, I i → u r i ≤ B i r := by
    rcases hs0.eq_or_lt with h | h
    · intro r hr i hi
      have hr0 : r = 0 := le_antisymm (h ▸ hr.2) hr.1
      subst hr0
      rw [hsol.1, Sd.zero i (not_mem_of_hop_pos hi.2)]
      exact (hBpos i 0 le_rfl).le
    · have : Icc 0 s ⊆ {r | ∀ i, I i → u r i ≤ B i r} := by
        rw [← closure_Ico h.ne]; exact closure_minimal h1 hCclosed
      exact this
  have h3 : ∀ i, I i → u s i < B i s := fun i hi =>
    (lemma3_improve_c hsol hγ hbox hKα hg hunreach hc hs0 (hεr s ⟨hs0, hsT⟩) h2 i hi).trans_lt
      (by have := hBpos i s hs0; simp only [hBdef] at this ⊢; linarith)
  have hOopen : IsOpen {r | ∀ i, I i → u r i < B i r} := by
    have : {r | ∀ i, I i → u r i < B i r} = ⋂ i, {r | I i → u r i < B i r} := by
      ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : I i
    · simp only [hi, true_implies]; exact isOpen_lt (hcu i) (hBc i)
    · simp only [hi, false_implies, ofPred_true]; exact isOpen_univ
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.1 hOopen s h3
  have hcontra : s + ε / 2 ≤ s := le_csInf hQne fun q hq => by
    by_contra hlt
    push Not at hlt
    obtain ⟨⟨hq0, hqT⟩, i, hi, hbad⟩ := hq
    by_cases hqs : q < s
    · exact absurd (h1 q ⟨hq0, hqs⟩ i hi) (not_le.2 hbad)
    · have hqb : q ∈ Metric.ball s ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      exact absurd (hball hqb i hi) (not_lt.2 hbad.le)
  linarith

/-- **Lemma 3 (a priori bound).** With `b = 4 c_* δ̄`, `M_k = b^k`, `ε₀ = 1/(2b)`: for every `i`
with `1 ≤ d(i) = k < ∞` and every `t ≥ 0` with `γ(1+t) ≤ ε₀`,
`u_i(t) ≤ M_k γ^k (1+t)^k e^{αt}`. -/
theorem lemma3 {i : V} (hr : ∃ k, Reach G Sd.S k i) (h1 : 1 ≤ hop G Sd.S i) {t : ℝ}
    (ht : 0 ≤ t) (hε : γ * (1 + t) ≤ 1 / (2 * bconst G R K)) :
    u t i ≤ bconst G R K ^ hop G Sd.S i * γ ^ hop G Sd.S i * (1 + t) ^ hop G Sd.S i
      * exp (R.α * t) := by
  have hbox' : ∀ t, 0 ≤ t → ∀ i, uext u t i ∈ Icc (0 : ℝ) 1 :=
    fun t ht i => by rw [uext_eq ht]; exact hbox t ht i
  have hun' : ∀ j, (¬ ∃ k, Reach G Sd.S k j) → ∀ t, 0 ≤ t → uext u t j = 0 :=
    fun j hj t ht => by rw [uext_eq ht]; exact hunreach j hj t ht
  have := lemma3_c (sol_uext hsol) hγ hbox' hKα hg hun' (uext_continuous hsol) ht hε t
    ⟨ht, le_rfl⟩ i ⟨hr, h1⟩
  rw [uext_eq ht] at this
  calc u t i ≤ Bnd R (bconst G R K) γ (hop G Sd.S i) t := this
    _ = _ := by unfold Bnd; rw [mul_pow, mul_pow]

end lemma3

/-! ### Lemma 4 -/

/-- `η₁ := α/(16 e² K)`. -/
noncomputable def eta1 (R : Reaction) (K : ℝ) : ℝ := R.α / (16 * exp 1 ^ 2 * K)

/-- `C₁ := 2e²K/α + e δ_i`. -/
noncomputable def C1 (G : Graph V) (R : Reaction) (K : ℝ) (i : V) : ℝ :=
  2 * exp 1 ^ 2 * K / R.α + exp 1 * G.deg i

lemma mem_of_reach_zero {G : Graph V} {S : Finset V} {i : V} (h : Reach G S 0 i) : i ∈ S := by
  obtain ⟨s, hs, hpos⟩ := h
  rw [pow_zero, Matrix.one_apply] at hpos
  split_ifs at hpos with h
  · exact h ▸ hs
  · exact absurd hpos (lt_irrefl 0)

lemma one_le_hop_of_not_mem {G : Graph V} {S : Finset V} {i : V} (hr : ∃ k, Reach G S k i)
    (hi : i ∉ S) : 1 ≤ hop G S i := by
  by_contra h
  have h0 : hop G S i = 0 := by omega
  have := hop_spec hr
  rw [h0] at this
  exact hi (mem_of_reach_zero this)

/-- The hitting set `{r ≥ 0 : u_i(r) ≥ η}` whose infimum is `firstTime η u i`. -/
lemma firstTime_eq (η : ℝ) (u : ℝ → V → ℝ) (i : V) :
    firstTime η u i = sInf {r : ℝ | 0 ≤ r ∧ η ≤ u r i} := rfl

/-- If `t ≤ s_i` (with `s_i = firstTime`), then `u_i < η` on `[0,t)`. -/
lemma before_of_le_firstTime {η : ℝ} {u : ℝ → V → ℝ} {i : V} {t : ℝ}
    (h : t ≤ firstTime η u i) : ∀ r ∈ Ico 0 t, u r i < η := by
  intro r hr
  have hbdd : BddBelow {r : ℝ | 0 ≤ r ∧ η ≤ u r i} := ⟨0, fun q hq => hq.1⟩
  have := notMem_of_lt_csInf (lt_of_lt_of_le hr.2 h) hbdd
  simp only [mem_setOf_eq, not_and, not_le] at this
  exact this hr.1

/-- When `u_i` does reach `η`, "`u_i < η` on `[0,t)`" is exactly `t ≤ s_i`. -/
lemma before_iff_le_firstTime {η : ℝ} {u : ℝ → V → ℝ} {i : V} {t : ℝ} (ht : 0 ≤ t)
    (hne : ∃ r, 0 ≤ r ∧ η ≤ u r i) :
    (∀ r ∈ Ico 0 t, u r i < η) ↔ t ≤ firstTime η u i := by
  refine ⟨fun h => le_csInf hne fun q hq => ?_, before_of_le_firstTime⟩
  by_contra hlt
  push Not at hlt
  exact absurd hq.2 (not_le.2 (h q ⟨hq.1, hlt⟩))

section lemma4

variable {G : Graph V} {R : Reaction} {Sd : Seeds V} {γ : ℝ} {u : ℝ → V → ℝ}

variable (hsol : IsSol G R γ Sd.χ u) (hγ : 0 < γ)
  (hbox : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc (0 : ℝ) 1) {K : ℝ} (hKα : R.α ≤ K)
  (hg : ∀ x ∈ Icc (0 : ℝ) 1, |R.f x - R.α * x| ≤ K * x ^ 2)
include hsol hγ hbox hKα hg

/-- Inequality (2) of the paper, in multiplicative form. -/
lemma ineq2_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {t : ℝ} (ht : 0 ≤ t)
    (hρ : rhof G R γ u i t < R.α / (exp 1 * K)) :
    drive G R γ u i t * (1 - exp 1 ^ 2 * K / R.α * rhof G R γ u i t
        - exp 1 * γ * G.deg i * t) ≤ Ef R u i t ∧
      Ef R u i t ≤ drive G R γ u i t * exp (exp 1 * K * rhof G R γ u i t / R.α) := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  obtain ⟨hX, -, hE, -, -⟩ := lemma2b_c hsol hγ hbox hKα hg hc hi ht hρ
  set A := drive G R γ u i t with hA
  set ρ := rhof G R γ u i t with hρdef
  have hA0 : 0 ≤ A := drive_nonneg_c hc hbox hγ.le ht
  have hcu : Continuous fun s => u s i := (continuous_apply i).comp hc
  have hEc := Ef_continuous (R := R) hc i
  refine ⟨?_, ?_⟩
  · have h1 := lemma1E hsol i ht
    have hE0 : Ef R u i 0 = 0 := by simp [Ef, hsol.1, Sd.zero i hi]
    -- Z_i(t) ≤ t e A
    have hZ : Zf R u i t ≤ t * (exp 1 * A) := by
      have := intervalIntegral.integral_mono_on (μ := volume) ht (hEc.intervalIntegrable 0 t)
        ((continuous_const (y := exp 1 * A)).intervalIntegrable (μ := volume) 0 t) hE
      have h' : Zf R u i t ≤ ∫ _ in (0:ℝ)..t, exp 1 * A := this
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h'
      linarith
    -- ∫ u_i E_i ≤ e A X(t)
    have hJ : ∫ s in (0 : ℝ)..t, u s i * Ef R u i s ≤ (∫ s in (0 : ℝ)..t, u s i) * (exp 1 * A) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on ht ((hcu.mul hEc).intervalIntegrable _ _)
        ((hcu.mul continuous_const).intervalIntegrable _ _)
        fun s hs => mul_le_mul_of_nonneg_left (hE s hs) (hbox s hs.1 i).1
    have hG : -(K * ∫ s in (0 : ℝ)..t, u s i * Ef R u i s)
        ≤ ∫ s in (0 : ℝ)..t, exp (-R.α * s) * (R.f (u s i) - R.α * u s i) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      have hgc : Continuous fun s => exp (-R.α * s) * (R.f (u s i) - R.α * u s i) :=
        (by fun_prop : Continuous fun s : ℝ => exp (-R.α * s)).mul
          (((f_cont R).comp hcu).sub (continuous_const.mul hcu))
      exact intervalIntegral.integral_mono_on ht
        ((continuous_const.mul (hcu.mul hEc)).neg.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _) fun s hs => g_lower hg (hbox s hs.1 i)
    have hXt := hX t ⟨ht, le_rfl⟩
    unfold Xf at hXt
    have hγδ : 0 ≤ γ * G.deg i := mul_nonneg hγ.le (deg_nonneg G i)
    have e1 : γ * G.deg i * Zf R u i t ≤ γ * G.deg i * (t * (exp 1 * A)) :=
      mul_le_mul_of_nonneg_left hZ hγδ
    have e2 : K * ∫ s in (0 : ℝ)..t, u s i * Ef R u i s
        ≤ K * ((exp 1 * A) * (exp 1 * ρ / R.α)) := by
      refine mul_le_mul_of_nonneg_left (hJ.trans ?_) hK.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hXt (by positivity)
    have e3 : A * (1 - exp 1 ^ 2 * K / R.α * ρ - exp 1 * γ * G.deg i * t)
        = A - γ * G.deg i * (t * (exp 1 * A)) - K * ((exp 1 * A) * (exp 1 * ρ / R.α)) := by
      ring
    rw [e3]
    linarith
  · have h2a := lemma2a_c hsol hγ hbox hKα hg hc hi ht
    refine h2a.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA0)
    have := mul_le_mul_of_nonneg_left (hX t ⟨ht, le_rfl⟩) hK.le
    calc K * Xf u i t ≤ K * (exp 1 * ρ / R.α) := this
      _ = exp 1 * K * ρ / R.α := by ring

lemma le_of_before_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {η : ℝ} (hη0 : 0 < η) {t : ℝ}
    (ht : 0 ≤ t) (hbef : ∀ r ∈ Ico 0 t, u r i < η) : ∀ r ∈ Icc 0 t, u r i ≤ η := by
  rcases ht.eq_or_lt with h0 | hpos
  · intro r hr
    have : r = 0 := le_antisymm (h0 ▸ hr.2) hr.1
    subst this
    rw [hsol.1, Sd.zero i hi]; exact hη0.le
  · have hcl : IsClosed {r | u r i ≤ η} :=
      isClosed_le ((continuous_apply i).comp hc) continuous_const
    have : Icc 0 t ⊆ {r | u r i ≤ η} := by
      rw [← closure_Ico hpos.ne]
      exact closure_minimal (fun r hr => (hbef r hr).le) hcl
    exact this

lemma two_eta_lt {η : ℝ} (hη0 : 0 < η) (hη : η ≤ eta1 R K) : 2 * η < R.α / (exp 1 * K) := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  have he1 : 1 < exp 1 := by have := add_one_lt_exp (x := 1) one_ne_zero; linarith
  have h1 : 2 * eta1 R K = R.α / (8 * exp 1 ^ 2 * K) := by unfold eta1; field_simp; ring
  have h2 : R.α / (8 * exp 1 ^ 2 * K) < R.α / (exp 1 * K) := by
    apply div_lt_div_of_pos_left hα (by positivity)
    have : exp 1 * K < 8 * exp 1 * (exp 1 * K) := by
      have : 0 < exp 1 * K := by positivity
      nlinarith
    nlinarith
  linarith

lemma lemma4a_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {η T : ℝ} (hη0 : 0 < η)
    (hη : η ≤ eta1 R K) (hT : exp 1 * γ * G.deg i * T ≤ 1 / 8) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hbef : ∀ r ∈ Ico 0 t, u r i < η) : rhof G R γ u i t ≤ 2 * η := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  have hle := le_of_before_c hsol hγ hbox hKα hg hc hi hη0 ht hbef
  by_contra h
  push Not at h
  obtain ⟨t₁, ht₁, hρ₁⟩ : 2 * η ∈ rhof G R γ u i '' Icc 0 t :=
    intermediate_value_Icc ht (rhof_continuous hc i).continuousOn
      ⟨by rw [rhof_zero]; linarith, h.le⟩
  have h2η := two_eta_lt hsol hγ hbox hKα hg hη0 hη
  have hin := (ineq2_c hsol hγ hbox hKα hg hc hi ht₁.1 (hρ₁ ▸ h2η)).1
  rw [hρ₁] at hin
  have hb1 : exp 1 ^ 2 * K / R.α * (2 * η) ≤ 1 / 8 := by
    have : exp 1 ^ 2 * K / R.α * (2 * eta1 R K) = 1 / 8 := by unfold eta1; field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb2 : exp 1 * γ * G.deg i * t₁ ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (ht₁.2.trans htT) ?_) hT
    have := deg_nonneg G i; positivity
  have hA0 : 0 ≤ drive G R γ u i t₁ := drive_nonneg_c hc hbox hγ.le ht₁.1
  have hE : 3 / 4 * drive G R γ u i t₁ ≤ Ef R u i t₁ := by
    refine le_trans ?_ hin
    nlinarith
  have hu : 3 / 4 * (2 * η) ≤ u t₁ i := by
    rw [u_eq_Ef_mul R u i t₁, ← hρ₁, rhof_eq]
    have := mul_le_mul_of_nonneg_right hE (exp_pos (R.α * t₁)).le
    linarith
  have := hle t₁ ht₁
  linarith

lemma lemma4b_c (hc : Continuous u) {i : V} (hi : i ∉ Sd.S) {η T : ℝ} (hη0 : 0 < η)
    (hη : η ≤ eta1 R K) (hT : exp 1 * γ * G.deg i * T ≤ 1 / 8) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (hbef : ∀ r ∈ Ico 0 t, u r i < η) :
    (1 - C1 G R K i * (η + γ * T)) * drive G R γ u i t ≤ Ef R u i t ∧
      Ef R u i t ≤ (1 + C1 G R K i * η) * drive G R γ u i t := by
  have hα := alpha_pos R
  have hK : 0 < K := hα.trans_le hKα
  have he := exp_pos 1
  have he2 : 2 ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hδ := deg_nonneg G i
  have ha := lemma4a_c hsol hγ hbox hKα hg hc hi hη0 hη hT ht htT hbef
  have h2η := two_eta_lt hsol hγ hbox hKα hg hη0 hη
  have hρ0 : 0 ≤ rhof G R γ u i t := rhof_nonneg_c hc hbox hγ.le ht
  obtain ⟨hlo, hup⟩ := ineq2_c hsol hγ hbox hKα hg hc hi ht (ha.trans_lt h2η)
  have hA0 : 0 ≤ drive G R γ u i t := drive_nonneg_c hc hbox hγ.le ht
  set ρ := rhof G R γ u i t
  have hT0 : 0 ≤ T := ht.trans htT
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hA0 |>.trans_eq (mul_comm _ _)) hlo, ?_⟩
  · -- `e²K/α ρ + eγδt ≤ C₁(η + γT)`
    have e1 : exp 1 ^ 2 * K / R.α * ρ ≤ 2 * exp 1 ^ 2 * K / R.α * η := by
      have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ exp 1 ^ 2 * K / R.α)
      calc exp 1 ^ 2 * K / R.α * ρ ≤ exp 1 ^ 2 * K / R.α * (2 * η) := this
        _ = 2 * exp 1 ^ 2 * K / R.α * η := by ring
    have e2 : exp 1 * γ * G.deg i * t ≤ exp 1 * G.deg i * (γ * T) := by
      have := mul_le_mul_of_nonneg_left htT (by positivity : 0 ≤ exp 1 * γ * G.deg i)
      linarith
    have e3 : 0 ≤ exp 1 * G.deg i * η := by positivity
    have e4 : 0 ≤ 2 * exp 1 ^ 2 * K / R.α * (γ * T) := by positivity
    unfold C1
    nlinarith
  · -- `exp y ≤ 1 + 2y ≤ 1 + C₁ η`
    set y := exp 1 * K * ρ / R.α with hy
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y ≤ 2 * exp 1 * K / R.α * η := by
      have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ exp 1 * K / R.α)
      calc y = exp 1 * K / R.α * ρ := by rw [hy]; ring
        _ ≤ exp 1 * K / R.α * (2 * η) := this
        _ = 2 * exp 1 * K / R.α * η := by ring
    have hy1 : y ≤ 1 := by
      have h' : 2 * exp 1 * K / R.α * eta1 R K = 1 / (8 * exp 1) := by
        unfold eta1; field_simp; ring
      have h'' : 1 / (8 * exp 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ 2 * exp 1 * K / R.α)
      linarith
    have hexp : exp y ≤ 1 + 2 * y := by
      have := abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
      rw [abs_of_nonneg hy0] at this
      have := le_abs_self (exp y - 1)
      linarith
    have hC : 1 + 2 * y ≤ 1 + C1 G R K i * η := by
      have : 2 * (2 * exp 1 * K / R.α * η) ≤ 2 * exp 1 ^ 2 * K / R.α * η := by
        have h4 : 2 * (2 * exp 1 * K / R.α * η) = (4 * exp 1) * (K / R.α * η) := by ring
        have h5 : 2 * exp 1 ^ 2 * K / R.α * η = (2 * exp 1 ^ 2) * (K / R.α * η) := by ring
        rw [h4, h5]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e3 : 0 ≤ exp 1 * G.deg i * η := by positivity
      unfold C1
      nlinarith
    calc Ef R u i t ≤ drive G R γ u i t * exp y := hup
      _ ≤ drive G R γ u i t * (1 + C1 G R K i * η) :=
          mul_le_mul_of_nonneg_left (hexp.trans hC) hA0
      _ = (1 + C1 G R K i * η) * drive G R γ u i t := by ring

lemma drive_pos_c (hc : Continuous u) {i : V} (hr : ∃ k, Reach G Sd.S k i) (hi : i ∉ Sd.S)
    (hposu : ∀ j, (∃ k, Reach G Sd.S k j) → ∀ t, 0 < t → 0 < u t j) {t : ℝ} (ht : 0 < t) :
    0 < drive G R γ u i t := by
  obtain ⟨j, hw, hj⟩ := exists_pred hr (one_le_hop_of_not_mem hr hi)
  have hZ : 0 < Zf R u j t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((Ef_continuous hc j).intervalIntegrable _ _)
      (fun r hr' => mul_pos (exp_pos _) (hposu j ⟨_, hj⟩ r hr'.1)) ht
  unfold drive
  refine mul_pos hγ (lt_of_lt_of_le (mul_pos hw hZ) ?_)
  exact Finset.single_le_sum (f := fun l => G.w i l * Zf R u l t)
    (fun l _ => mul_nonneg (G.nonneg i l) (Zf_nonneg_c hc hbox ht.le)) (Finset.mem_univ j)

end lemma4

end FTD.Net.LP
