/-
  Non-vacuity instance for Theorems 1 and 2 of paper 1 (written by the hostile referee).

  * Reaction: logistic growth `f(u) = u(1 − u)` on `[0,1]`, extended to `ℝ` through the clamp
    `c(u) = max (min u 1) 0`, i.e. `f(u) = c(u)(1 − c(u))` (so `f = 0` outside `[0,1]`); this
    is globally Lipschitz (constant 1), `f' = 1 − 2u` on `[0,1]`, `α = f'(0) = 1`.
  * Graph: two regions `0` (seed) and `1`, with the single edge `w 1 0 = 1`.
  * Seeds: `S = {0}`, `χ 0 = 1/2`, `χ 1 = 0`.

  We prove `1 ∉ S`, `1` is reachable with hop distance `d(1) = 1`, and derive the conclusions of
  `theorem1`, `theorem2` (and `corollary3_full`) for this instance with no remaining hypotheses,
  using the solutions given by `exists_seeds_and_sols`.  For `d = 1` the right-hand sides reduce
  to `τ = L − log A₀ + h(θ) + o(1)` and `τ^lin = L − log L + log(2θ) + o(1)`; these reduced
  forms are proved too, as a check that `thm1RHS`/`thm2RHS` specialise to what the paper says.
-/
import FTD.Theorem1

open Real Filter Topology Set

namespace FTD.Net.Instance

/-- The clamp `c(u) = max (min u 1) 0`. -/
noncomputable def clamp01 (u : ℝ) : ℝ := max (min u 1) 0

lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

lemma clamp01_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  unfold clamp01; rw [min_eq_left hu.2, max_eq_left hu.1]

lemma abs_clamp01_sub (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  calc |max (min x 1) 0 - max (min y 1) 0| ≤ |min x 1 - min y 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x - y| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

/-- Logistic reaction extended by the clamp. -/
noncomputable def flog (u : ℝ) : ℝ := clamp01 u * (1 - clamp01 u)

lemma flog_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : flog u = u * (1 - u) := by
  unfold flog; rw [clamp01_of_mem hu]

lemma flog_lip : LipschitzWith 1 flog := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have hx := clamp01_mem x
  have hy := clamp01_mem y
  have h := abs_clamp01_sub x y
  have e : flog x - flog y = (clamp01 x - clamp01 y) * (1 - clamp01 x - clamp01 y) := by
    unfold flog; ring
  rw [e, abs_mul]
  have h1 : |1 - clamp01 x - clamp01 y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  calc |clamp01 x - clamp01 y| * |1 - clamp01 x - clamp01 y|
      ≤ |clamp01 x - clamp01 y| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |x - y| := by rw [mul_one]; exact h

/-- The logistic reaction as a `Reaction` (hypothesis (H) plus global Lipschitz). -/
noncomputable def Rlog : Reaction where
  f := flog
  f' := fun u => 1 - 2 * u
  lip := 1
  f_lip := flog_lip
  hasDeriv := by
    intro u hu
    have hd : HasDerivAt (fun v : ℝ => v * (1 - v)) (1 - 2 * u) u := by
      have := (hasDerivAt_id' u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u))
      convert this using 1; simp only [Pi.sub_apply]; ring
    refine hd.hasDerivWithinAt.congr (fun v hv => flog_of_mem hv) (flog_of_mem hu)
  f'_lip := by
    refine ⟨2, LipschitzWith.lipschitzOnWith ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have : (1 - 2 * x) - (1 - 2 * y) = -2 * (x - y) := by ring
    rw [this, abs_mul]; norm_num
  f_zero := by rw [flog_of_mem ⟨le_rfl, zero_le_one⟩]; ring
  f_one := by rw [flog_of_mem ⟨zero_le_one, le_rfl⟩]; ring
  f_pos := by
    intro u hu
    rw [flog_of_mem ⟨hu.1.le, hu.2.le⟩]
    exact mul_pos hu.1 (by linarith [hu.2])
  α_pos := by norm_num

lemma Rlog_α : Rlog.α = 1 := by simp [Reaction.α, Rlog]

/-- Two regions, single edge `0 → 1` of weight 1 (`w 1 0 = 1`). -/
def G2 : Graph (Fin 2) where
  w := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  nonneg := by intro i j; split_ifs <;> norm_num
  diag := by intro i; fin_cases i <;> simp

/-- One seed `0` with `χ 0 = 1/2`. -/
noncomputable def S2 : Seeds (Fin 2) where
  S := {0}
  χ := fun i => if i = 0 then 1 / 2 else 0
  nonempty := Finset.singleton_nonempty 0
  pos := by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; norm_num
  le_one := by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; norm_num
  zero := by intro i hi; rw [Finset.mem_singleton] at hi; simp [hi]

lemma m_not_seed : (1 : Fin 2) ∉ S2.S := by simp [S2]

lemma mat_10 : G2.mat 1 0 = 1 := by simp [Graph.mat, G2]

lemma mat_one_zero : (G2.mat ^ 1) 1 0 = 1 := by rw [pow_one, mat_10]

lemma reach1 : Reach G2 S2.S 1 1 := ⟨0, by simp [S2], by rw [mat_one_zero]; norm_num⟩

lemma m_reachable : ∃ k, Reach G2 S2.S k 1 := ⟨1, reach1⟩

lemma hop_m : hop G2 S2.S 1 = 1 :=
  le_antisymm (hop_le G2 S2.S reach1) (one_le_hop G2 S2.S m_not_seed m_reachable)

lemma chainSum_m (a : Fin 2 → ℝ) : chainSum G2 S2.S a (hop G2 S2.S 1) 1 = a 0 := by
  rw [hop_m, chainSum]
  simp [S2, mat_10]

/-- **Theorem 1 on the instance**, for every family of solutions. -/
theorem thm1_inst (U : Fin 2 → ℝ → ℝ) (hU : ∀ s ∈ S2.S, IsScalarSol Rlog (S2.χ s) (U s))
    (u : ℝ → ℝ → Fin 2 → ℝ) (hu : ∀ γ, 0 < γ → IsSol G2 Rlog γ S2.χ (u γ)) :
    Tendsto (fun γ => hitTime (1 / 2) (u γ) 1
        - thm1RHS Rlog (1 / 2) (chainSum G2 S2.S (fun s => amp Rlog (U s)) (hop G2 S2.S 1) 1)
            (hop G2 S2.S 1) γ) (𝓝[>] 0) (𝓝 0) :=
  theorem1 G2 Rlog S2 ⟨by norm_num, by norm_num⟩ U hU u hu m_not_seed m_reachable

/-- **Theorem 2 on the instance**, for every family of linear solutions. -/
theorem thm2_inst (ul : ℝ → ℝ → Fin 2 → ℝ) (hul : ∀ γ, 0 < γ → IsLinSol G2 Rlog γ S2.χ (ul γ)) :
    Tendsto (fun γ => hitTime (1 / 2) (ul γ) 1
        - thm2RHS Rlog (1 / 2) (chainSum G2 S2.S S2.χ (hop G2 S2.S 1) 1) (hop G2 S2.S 1) γ)
      (𝓝[>] 0) (𝓝 0) :=
  theorem2 G2 Rlog S2 ⟨by norm_num, by norm_num⟩ ul hul m_not_seed m_reachable

/-- Reduced form of Theorem 1 for `d = 1`, `α = 1`: `τ − (L − log A₀ + h(1/2)) → 0`. -/
theorem thm1_inst_reduced (U : Fin 2 → ℝ → ℝ) (hU : ∀ s ∈ S2.S, IsScalarSol Rlog (S2.χ s) (U s))
    (u : ℝ → ℝ → Fin 2 → ℝ) (hu : ∀ γ, 0 < γ → IsSol G2 Rlog γ S2.χ (u γ)) :
    Tendsto (fun γ => hitTime (1 / 2) (u γ) 1
        - (Lg γ - Real.log (amp Rlog (U 0)) + hfun Rlog (1 / 2))) (𝓝[>] 0) (𝓝 0) := by
  refine (thm1_inst U hU u hu).congr fun γ => ?_
  rw [chainSum_m, hop_m, thm1RHS, Rlog_α]
  simp [cconst]

/-- Reduced form of Theorem 2 for `d = 1`, `α = 1`, `W^χ = 1/2`, `θ = 1/2`:
`τ^lin − (L − log L) → 0`. -/
theorem thm2_inst_reduced (ul : ℝ → ℝ → Fin 2 → ℝ)
    (hul : ∀ γ, 0 < γ → IsLinSol G2 Rlog γ S2.χ (ul γ)) :
    Tendsto (fun γ => hitTime (1 / 2) (ul γ) 1 - (Lg γ - Real.log (Lg γ))) (𝓝[>] 0) (𝓝 0) := by
  refine (thm2_inst ul hul).congr fun γ => ?_
  rw [chainSum_m, hop_m, thm2RHS, Rlog_α]
  simp [S2]

/-- **Non-vacuity, fully discharged**: solutions exist (`exists_seeds_and_sols`) and for them the
conclusions of Theorems 1, 2 and Corollary 3 hold on this instance; no hypotheses remain. -/
theorem instance_conclusions :
    ∃ (U : Fin 2 → ℝ → ℝ) (u ul : ℝ → ℝ → Fin 2 → ℝ),
      (∀ s ∈ S2.S, IsScalarSol Rlog (S2.χ s) (U s)) ∧
      (∀ γ, 0 < γ → IsSol G2 Rlog γ S2.χ (u γ)) ∧
      (∀ γ, 0 < γ → IsLinSol G2 Rlog γ S2.χ (ul γ)) ∧
      Tendsto (fun γ => hitTime (1 / 2) (u γ) 1
        - (Lg γ - Real.log (amp Rlog (U 0)) + hfun Rlog (1 / 2))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ => hitTime (1 / 2) (ul γ) 1 - (Lg γ - Real.log (Lg γ))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ => hitTime (1 / 2) (u γ) 1 - hitTime (1 / 2) (ul γ) 1) (𝓝[>] 0) atTop ∧
      (∀ γ, 0 < γ → ∀ t, 0 ≤ t → ∀ i, u γ t i ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨U, u, ul, hU, hu, hul⟩ := exists_seeds_and_sols G2 Rlog S2
  refine ⟨U, u, ul, hU, hu, hul, thm1_inst_reduced U hU u hu, thm2_inst_reduced ul hul,
    (corollary3_full G2 Rlog S2 ⟨by norm_num, by norm_num⟩ U hU u hu ul hul m_not_seed
      m_reachable).2, fun γ hγ => sol_mem_Icc G2 Rlog S2 hγ (hu γ hγ)⟩

end FTD.Net.Instance

#print axioms FTD.Net.Instance.instance_conclusions
#print axioms FTD.Net.Instance.thm1_inst
#print axioms FTD.Net.Instance.thm2_inst
