import FTD.Model
open Real Filter Topology MeasureTheory Set

set_option linter.unusedSectionVars false

namespace FTD.Net

/-- `y ↦ (max y 0)^2` is differentiable with derivative `2 max y 0`. -/
lemma hasDerivAt_posSq (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have hev : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (le_of_lt (mem_Iio.mp hy))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev
  · subst h
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => (max (0 + h) 0) ^ 2 - (max 0 0) ^ 2 - h • (0:ℝ)) =O[𝓝 0]
        fun h : ℝ => h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_zero, norm_pow, Real.norm_eq_abs, one_mul]
      rcases le_total h 0 with hh | hh
      · simp [max_eq_right hh]; positivity
      · simp [max_eq_left hh]
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have hev : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (le_of_lt (mem_Ioi.mp hy))]
    rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat] at this
    convert this.congr_of_eventuallyEq hev using 1
    ring

/-- Grönwall with zero data: a function with `φ(0) ≤ 0` and right derivative `≤ K φ` stays `≤ 0`. -/
lemma le_zero_of_deriv_le {φ φ' : ℝ → ℝ} {K : ℝ} (hcont : ContinuousOn φ (Ici 0))
    (hder : ∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici t) t) (h0 : φ 0 ≤ 0)
    (hbound : ∀ t, 0 ≤ t → φ' t ≤ K * φ t) : ∀ t, 0 ≤ t → φ t ≤ 0 := by
  intro t ht
  have := le_gronwallBound_of_liminf_deriv_right_le (f := φ) (f' := φ') (δ := 0) (K := K) (ε := 0)
    (a := 0) (b := t) (hcont.mono Icc_subset_Ici_self)
    (fun x hx r hr => (hder x hx.1).liminf_right_slope_le hr) h0
    (fun x hx => by simpa using hbound x hx.1) t ⟨ht, le_rfl⟩
  simpa [gronwallBound_ε0_δ0] using this


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonnegativity for a quasi-monotone system on a set `N` of regions closed under predecessors:
if `u_i' = γ Σ_j w_ij (u_j − u_i) + g(u_i)` on `[0,∞)` with `w ≥ 0`, `γ ≥ 0`, `g` globally
Lipschitz, `g 0 = 0`, `u_i(0) ≥ 0` for `i ∈ N`, and `w_ij = 0` for `i ∈ N`, `j ∉ N`, then
`u_i(t) ≥ 0` for `i ∈ N`, `t ≥ 0`. (Gronwall on `Σ_{i∈N} (max(−u_i,0))²`.) -/
lemma nonneg_on (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) {γ : ℝ} (hγ : 0 ≤ γ) (g : ℝ → ℝ)
    {L : NNReal} (hg : LipschitzWith L g) (hg0 : g 0 = 0) (N : Finset V)
    (hN : ∀ i ∈ N, ∀ j, j ∉ N → w i j = 0) (u : ℝ → V → ℝ)
    (hder : ∀ i, ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => u t i)
      (γ * ∑ j, w i j * (u t j - u t i) + g (u t i)) (Ici 0) t)
    (h0 : ∀ i ∈ N, 0 ≤ u 0 i) : ∀ t, 0 ≤ t → ∀ i ∈ N, 0 ≤ u t i := by
  set φ : ℝ → ℝ := fun t => ∑ i ∈ N, (max (-u t i) 0) ^ 2 with hφ
  set φ' : ℝ → ℝ := fun t => ∑ i ∈ N, 2 * max (-u t i) 0 *
      (-(γ * ∑ j, w i j * (u t j - u t i) + g (u t i))) with hφ'
  have hderφ : ∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici 0) t := by
    intro t ht
    apply HasDerivWithinAt.fun_sum
    intro i _
    exact (hasDerivAt_posSq (-u t i)).comp_hasDerivWithinAt t (hder i t ht).neg
  have hcont : ContinuousOn φ (Ici 0) := fun t ht => (hderφ t ht).continuousWithinAt
  set W : ℝ := ∑ i, ∑ j, w i j
  have hsq : ∀ t, ∀ k ∈ N, (max (-u t k) 0) ^ 2 ≤ φ t := fun t k hk =>
    Finset.single_le_sum (f := fun i => (max (-u t i) 0) ^ 2) (fun i _ => sq_nonneg _) hk
  have hφnn : ∀ t, 0 ≤ φ t := fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbound : ∀ t, 0 ≤ t → φ' t ≤ (2 * γ * W + 2 * L) * φ t := by
    intro t _
    have key : ∀ i ∈ N, 2 * max (-u t i) 0 * (-(γ * ∑ j, w i j * (u t j - u t i) + g (u t i)))
        ≤ 2 * γ * (∑ j, w i j) * φ t + 2 * L * (max (-u t i) 0) ^ 2 := by
      intro i hi
      set n := max (-u t i) 0
      have hn0 : 0 ≤ n := le_max_right _ _
      have hn1 : -u t i ≤ n := le_max_left _ _
      have hnc : n * u t i = -n ^ 2 := by
        rcases le_total (-u t i) 0 with h | h
        · simp [n, max_eq_right h]
        · simp [n, max_eq_left h]; ring
      -- coupling terms
      have hj : ∀ j, -(n * (w i j * (u t j - u t i))) ≤ w i j * φ t := by
        intro j
        by_cases hjN : j ∈ N
        · have hm0 : 0 ≤ max (-u t j) 0 := le_max_right _ _
          have hm1 : -u t j ≤ max (-u t j) 0 := le_max_left _ _
          have h1 : -(n * (u t j - u t i)) ≤ n * max (-u t j) 0 := by nlinarith
          have h2 : n * max (-u t j) 0 ≤ φ t := by
            nlinarith [hsq t i hi, hsq t j hjN]
          have := hw i j
          nlinarith
        · rw [hN i hi j hjN]; simp
      have hsum : -(n * (γ * ∑ j, w i j * (u t j - u t i))) ≤ γ * (∑ j, w i j) * φ t := by
        have : -(n * ∑ j, w i j * (u t j - u t i)) ≤ (∑ j, w i j) * φ t := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => hj j
        nlinarith
      -- reaction term
      have hgl : |g (u t i)| ≤ L * |u t i| := by
        have := hg.dist_le_mul (u t i) 0
        simpa [Real.dist_eq, hg0] using this
      have hna : n * |u t i| = n ^ 2 := by
        rcases le_total (-u t i) 0 with h | h
        · simp [n, max_eq_right h]
        · simp [n, max_eq_left h, abs_of_nonpos (by linarith : u t i ≤ 0)]; ring
      have hr : -(n * g (u t i)) ≤ L * n ^ 2 := by
        have h1 : -(n * g (u t i)) ≤ n * |g (u t i)| := by
          nlinarith [neg_abs_le (g (u t i))]
        have h2 : n * |g (u t i)| ≤ n * (L * |u t i|) := mul_le_mul_of_nonneg_left hgl hn0
        have h3 : n * (L * |u t i|) = L * n ^ 2 := by rw [← hna]; ring
        linarith
      nlinarith
    calc φ' t ≤ ∑ i ∈ N, (2 * γ * (∑ j, w i j) * φ t + 2 * L * (max (-u t i) 0) ^ 2) :=
          Finset.sum_le_sum key
      _ = 2 * γ * (∑ i ∈ N, ∑ j, w i j) * φ t + 2 * L * φ t := by
          simp only [φ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * γ * W * φ t + 2 * L * φ t := by
          have : ∑ i ∈ N, ∑ j, w i j ≤ W :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => Finset.sum_nonneg fun j _ => hw i j)
          have := hφnn t
          gcongr
      _ = (2 * γ * W + 2 * L) * φ t := by ring
  have hle := le_zero_of_deriv_le hcont
    (fun t ht => (hderφ t ht).mono (Ici_subset_Ici.mpr ht)) (by
      simp only [hφ]
      refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
      simp [max_eq_right (by linarith [h0 i hi] : -u 0 i ≤ 0)]) hbound
  intro t ht i hi
  have h1 := hsq t i hi
  have h2 := hle t ht
  have h3 : (max (-u t i) 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h4 : max (-u t i) 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  have := le_max_left (-u t i) 0
  linarith


/-! ### Solutions: components, continuity, invariance of `[0,1]^V` -/

section Sol
variable {G : Graph V} {R : Reaction} {γ : ℝ} {χ : V → ℝ} {u : ℝ → V → ℝ}

lemma IsSol.hasDerivWithinAt_comp (hu : IsSol G R γ χ u) (i : V) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => u t i) (γ * ∑ j, G.w i j * (u t j - u t i) + R.f (u t i))
      (Ici 0) t :=
  hasDerivWithinAt_pi.mp (hu.2 t ht) i

/-- Solutions are continuous on `[0,∞)`. -/
theorem IsSol.continuousOn (hu : IsSol G R γ χ u) : ContinuousOn u (Ici 0) :=
  fun t ht => (hu.2 t ht).continuousWithinAt

lemma IsSol.continuousOn_comp (hu : IsSol G R γ χ u) (i : V) :
    ContinuousOn (fun t => u t i) (Ici 0) :=
  fun t ht => (hu.hasDerivWithinAt_comp i ht).continuousWithinAt

/-- Lower face: `u ≥ 0` (paper §4.1, Nagumo / comparison; here Grönwall). -/
theorem IsSol.nonneg (hγ : 0 ≤ γ) (hu : IsSol G R γ χ u) (hχ : ∀ i, 0 ≤ χ i) :
    ∀ t, 0 ≤ t → ∀ i, 0 ≤ u t i := by
  intro t ht i
  refine nonneg_on G.w G.nonneg hγ R.f R.f_lip R.f_zero Finset.univ (by simp) u
    (fun i t ht => hu.hasDerivWithinAt_comp i ht) (fun i _ => ?_) t ht i (Finset.mem_univ _)
  rw [hu.1]; exact hχ i

/-- Upper face: `u ≤ 1`. Apply `nonneg_on` to `1 − u`, whose reaction `x ↦ −f(1−x)` vanishes
at `0` because `f 1 = 0`. -/
theorem IsSol.le_one (hγ : 0 ≤ γ) (hu : IsSol G R γ χ u) (hχ : ∀ i, χ i ≤ 1) :
    ∀ t, 0 ≤ t → ∀ i, u t i ≤ 1 := by
  have hg : LipschitzWith R.lip (fun x => -R.f (1 - x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := R.f_lip.dist_le_mul (1 - x) (1 - y)
    simp only [Real.dist_eq] at this ⊢
    rw [show -R.f (1 - x) - -R.f (1 - y) = -(R.f (1 - x) - R.f (1 - y)) by ring, abs_neg]
    calc _ ≤ _ := this
      _ = _ := by rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  have h := nonneg_on G.w G.nonneg hγ (fun x => -R.f (1 - x)) hg (by simp [R.f_one])
    Finset.univ (by simp) (fun t i => 1 - u t i) (fun i t ht => by
      have := (hu.hasDerivWithinAt_comp i ht).const_sub 1
      convert this using 1
      simp only [sub_sub_cancel]
      rw [show ∑ j, G.w i j * (1 - u t j - (1 - u t i)) = -∑ j, G.w i j * (u t j - u t i) by
        rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring]
      ring) (fun i _ => by rw [hu.1]; linarith [hχ i])
  intro t ht i
  linarith [h t ht i (Finset.mem_univ _)]

/-- **Invariance of `[0,1]^V`** for initial data in `[0,1]^V` and `γ ≥ 0`. -/
theorem IsSol.mem_Icc (hγ : 0 ≤ γ) (hu : IsSol G R γ χ u) (hχ : ∀ i, χ i ∈ Icc 0 1) :
    ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc 0 1 := fun t ht i =>
  ⟨hu.nonneg hγ (fun i => (hχ i).1) t ht i, hu.le_one hγ (fun i => (hχ i).2) t ht i⟩

end Sol

lemma Seeds.mem_Icc (Sd : Seeds V) (i : V) : Sd.χ i ∈ Icc 0 1 := by
  by_cases h : i ∈ Sd.S
  · exact ⟨(Sd.pos i h).le, Sd.le_one i h⟩
  · rw [Sd.zero i h]; exact ⟨le_rfl, zero_le_one⟩

/-- **Invariance (paper §4.1)**: for admissible seeds and `γ > 0`, `u(t) ∈ [0,1]^V` for `t ≥ 0`. -/
theorem sol_mem_Icc (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) : ∀ t, 0 ≤ t → ∀ i, u t i ∈ Icc 0 1 :=
  hu.mem_Icc hγ.le (Sd.mem_Icc)

/-! ### Scalar seed solutions -/

section Scalar
variable {R : Reaction} {x₀ : ℝ} {U : ℝ → ℝ}

lemma IsScalarSol.toIsSol (hU : IsScalarSol R x₀ U) :
    IsSol (V := Unit) ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl⟩ R 0 (fun _ => x₀)
      (fun t _ => U t) := by
  refine ⟨by ext; simp [hU.1], fun t ht => ?_⟩
  rw [hasDerivWithinAt_pi]
  intro i
  simpa [field] using hU.2 t ht

theorem IsScalarSol.continuousOn (hU : IsScalarSol R x₀ U) : ContinuousOn U (Ici 0) :=
  fun t ht => (hU.2 t ht).continuousWithinAt

lemma f_nonneg (R : Reaction) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ R.f x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h, R.f_zero]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h', R.f_one]
  exact (R.f_pos x ⟨h, h'⟩).le

/-- The scalar seed solution stays in `[x₀, 1]` when `x₀ ∈ [0,1]` (`f ≥ 0` on `[0,1]`). -/
theorem IsScalarSol.mem_Icc (hU : IsScalarSol R x₀ U) (hx : x₀ ∈ Icc 0 1) :
    ∀ t, 0 ≤ t → U t ∈ Icc x₀ 1 := by
  have h01 : ∀ t, 0 ≤ t → U t ∈ Icc 0 1 := fun t ht =>
    hU.toIsSol.mem_Icc le_rfl (fun _ => hx) t ht ()
  have hmono : MonotoneOn U (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hU.continuousOn ?_ ?_
    · rw [interior_Ici]; intro t ht
      exact ((hU.2 t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro t ht
      rw [((hU.2 t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact f_nonneg R (h01 t ht.le)
  intro t ht
  refine ⟨?_, (h01 t ht).2⟩
  have := hmono (mem_Ici.mpr le_rfl) ht ht
  rwa [hU.1] at this

end Scalar


/-! ### Reachability, hop distance and chain sums -/

section Reachability
variable (G : Graph V) (S : Finset V)

lemma mat_apply (i j : V) : G.mat i j = G.w i j := rfl

lemma mat_pow_nonneg (k : ℕ) (a b : V) : 0 ≤ (G.mat ^ k) a b := by
  induction k generalizing a with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (G.nonneg _ _) (ih l)

lemma mat_pow_succ_apply (k : ℕ) (a b : V) :
    (G.mat ^ (k + 1)) a b = ∑ j, G.w a j * (G.mat ^ k) j b := by
  rw [pow_succ', Matrix.mul_apply]; rfl

lemma mat_pow_succ_pos_iff (k : ℕ) (a b : V) :
    0 < (G.mat ^ (k + 1)) a b ↔ ∃ j, 0 < G.w a j ∧ 0 < (G.mat ^ k) j b := by
  rw [mat_pow_succ_apply]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∑ j, G.w a j * (G.mat ^ k) j b ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      rcases eq_or_lt_of_le (G.nonneg a j) with h0 | h0
      · rw [← h0, zero_mul]
      · have := le_antisymm (hne j h0) (mat_pow_nonneg G k j b)
        rw [this, mul_zero]
    linarith
  · rintro ⟨j, hj, hj'⟩
    exact Finset.sum_pos' (fun l _ => mul_nonneg (G.nonneg _ _) (mat_pow_nonneg G k l b))
      ⟨j, Finset.mem_univ _, mul_pos hj hj'⟩

/-- Chains of length `0` start and end at a seed. -/
lemma reach_zero_iff (m : V) : Reach G S 0 m ↔ m ∈ S := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hms
    · rwa [hms]
    · exact absurd h (lt_irrefl 0)
  · intro hm
    exact ⟨m, hm, by simp⟩

lemma reach_succ_iff (k : ℕ) (i : V) :
    Reach G S (k + 1) i ↔ ∃ j, 0 < G.w i j ∧ Reach G S k j := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨j, hj, hj'⟩ := (mat_pow_succ_pos_iff G k i s).mp h
    exact ⟨j, hj, s, hs, hj'⟩
  · rintro ⟨j, hj, s, hs, hj'⟩
    exact ⟨s, hs, (mat_pow_succ_pos_iff G k i s).mpr ⟨j, hj, hj'⟩⟩

/-- `m` is reachable from `S` (finite hop distance). -/
def Reachable (m : V) : Prop := ∃ k, Reach G S k m

lemma reach_hop {m : V} (h : ∃ k, Reach G S k m) : Reach G S (hop G S m) m := by
  classical
  unfold hop; rw [dif_pos h]; exact Nat.find_spec h

lemma hop_le {m : V} {k : ℕ} (h : Reach G S k m) : hop G S m ≤ k := by
  classical
  unfold hop; rw [dif_pos ⟨k, h⟩]; exact Nat.find_min' _ h

/-- Seeds have hop distance `0`. -/
theorem hop_seed {s : V} (hs : s ∈ S) : hop G S s = 0 :=
  Nat.le_zero.mp (hop_le G S ((reach_zero_iff G S s).mpr hs))

/-- A reachable region has hop distance `0` iff it is a seed. -/
theorem hop_eq_zero_iff {m : V} (h : ∃ k, Reach G S k m) : hop G S m = 0 ↔ m ∈ S := by
  constructor
  · intro h0
    have := reach_hop G S h
    rw [h0] at this
    exact (reach_zero_iff G S m).mp this
  · exact hop_seed G S

theorem one_le_hop {m : V} (hm : m ∉ S) (h : ∃ k, Reach G S k m) : 1 ≤ hop G S m := by
  rcases Nat.eq_zero_or_pos (hop G S m) with h0 | h0
  · exact absurd ((hop_eq_zero_iff G S h).mp h0) hm
  · exact h0

/-- If `w_ij > 0` and `j` is reachable, then `i` is reachable and `d(i) ≤ d(j) + 1`. -/
theorem hop_le_hop_add_one {i j : V} (hw : 0 < G.w i j) (hj : ∃ k, Reach G S k j) :
    (∃ k, Reach G S k i) ∧ hop G S i ≤ hop G S j + 1 := by
  have h : Reach G S (hop G S j + 1) i :=
    (reach_succ_iff G S _ i).mpr ⟨j, hw, reach_hop G S hj⟩
  exact ⟨⟨_, h⟩, hop_le G S h⟩

/-- An unreachable region only receives input from unreachable regions. -/
lemma w_eq_zero_of_unreached {i j : V} (hi : ¬ ∃ k, Reach G S k i) (hj : ∃ k, Reach G S k j) :
    G.w i j = 0 := by
  rcases eq_or_lt_of_le (G.nonneg i j) with h | h
  · exact h.symm
  · exact absurd (hop_le_hop_add_one G S h hj).1 hi

/-- For a seed, the chain sum of length `0` is its own amplitude: `𝒲_s = a_s`. -/
theorem chainSum_seed (a : V → ℝ) {s : V} (hs : s ∈ S) : chainSum G S a 0 s = a s := by
  unfold chainSum
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · intro h; exact absurd hs h

lemma chainSum_succ (a : V → ℝ) (k : ℕ) (m : V) :
    chainSum G S a (k + 1) m = ∑ j, G.w m j * chainSum G S a k j := by
  unfold chainSum
  simp_rw [mat_pow_succ_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

open Classical in
/-- **Path-weight recursion** (paper §2): for `m ∉ S` reachable with `d = d(m)`,
`chainSum a d m = Σ_{j ∈ P(m)} w_mj · chainSum a (d−1) j` with
`P(m) = {j : w_mj > 0, j reachable, d(j) = d − 1}`. -/
theorem chainSum_rec (a : V → ℝ) {m : V} (hm : m ∉ S) (hr : ∃ k, Reach G S k m) :
    chainSum G S a (hop G S m) m =
      ∑ j ∈ Finset.univ.filter (fun j => 0 < G.w m j ∧ (∃ k, Reach G S k j) ∧
          hop G S j = hop G S m - 1),
        G.w m j * chainSum G S a (hop G S m - 1) j := by
  classical
  have hd := one_le_hop G S hm hr
  conv_lhs => rw [show hop G S m = (hop G S m - 1) + 1 by omega]
  rw [chainSum_succ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · rcases eq_or_lt_of_le (G.nonneg m j) with h0 | h0
    · rw [← h0, zero_mul]
    · have hzero : ∀ s ∈ S, (G.mat ^ (hop G S m - 1)) j s = 0 := by
        intro s hs
        refine le_antisymm ?_ (mat_pow_nonneg G _ j s)
        by_contra hpos
        push Not at hpos
        have hrj : Reach G S (hop G S m - 1) j := ⟨s, hs, hpos⟩
        have h1 := hop_le G S hrj
        have h2 := (hop_le_hop_add_one G S h0 ⟨_, hrj⟩).2
        exact hj ⟨h0, ⟨_, hrj⟩, by omega⟩
      unfold chainSum
      rw [Finset.sum_eq_zero (fun s hs => by rw [hzero s hs, mul_zero]), mul_zero]

/-- Chain sums over shortest chains are positive when the seed amplitudes are. -/
theorem chainSum_pos {a : V → ℝ} (ha : ∀ s ∈ S, 0 < a s) {m : V} (hr : ∃ k, Reach G S k m) :
    0 < chainSum G S a (hop G S m) m := by
  obtain ⟨s, hs, h⟩ := reach_hop G S hr
  exact Finset.sum_pos' (fun s' hs' => mul_nonneg (ha s' hs').le (mat_pow_nonneg G _ m s'))
    ⟨s, hs, mul_pos (ha s hs) h⟩

end Reachability

/-! ### Unreached regions stay at `0`; reached regions become positive -/

/-- **`d(m) = ∞ ⇒ u_m ≡ 0`** (last claim of Theorem 1; paper §4.1). -/
theorem sol_unreached_zero (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) {m : V} (hm : ¬ ∃ k, Reach G Sd.S k m) :
    ∀ t, 0 ≤ t → u t m = 0 := by
  classical
  set N : Finset V := Finset.univ.filter (fun i => ¬ ∃ k, Reach G Sd.S k i)
  have hN : ∀ i ∈ N, ∀ j, j ∉ N → G.w i j = 0 := by
    intro i hi j hj
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
    exact w_eq_zero_of_unreached G Sd.S hi hj
  have hmN : m ∈ N := by
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm
  have h0 : ∀ i ∈ N, u 0 i = 0 := by
    intro i hi
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hu.1]
    exact Sd.zero i fun hs => hi ⟨0, (reach_zero_iff G Sd.S i).mpr hs⟩
  have hpos := nonneg_on G.w G.nonneg hγ.le R.f R.f_lip R.f_zero N hN u
    (fun i t ht => hu.hasDerivWithinAt_comp i ht) (fun i hi => (h0 i hi).ge)
  have hg : LipschitzWith R.lip (fun x => -R.f (-x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := R.f_lip.dist_le_mul (-x) (-y)
    simp only [Real.dist_eq] at this ⊢
    rw [show -R.f (-x) - -R.f (-y) = -(R.f (-x) - R.f (-y)) by ring, abs_neg]
    calc _ ≤ _ := this
      _ = _ := by rw [show -x - -y = -(x - y) by ring, abs_neg]
  have hneg := nonneg_on G.w G.nonneg hγ.le (fun x => -R.f (-x)) hg (by simp [R.f_zero]) N hN
    (fun t i => -u t i) (fun i t ht => by
      have := (hu.hasDerivWithinAt_comp i ht).neg
      convert this using 1
      simp only [neg_neg]
      rw [show ∑ j, G.w i j * (-u t j - -u t i) = -∑ j, G.w i j * (u t j - u t i) by
        rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring]
      ring) (fun i hi => by simp [h0 i hi])
  intro t ht
  exact le_antisymm (by linarith [hneg t ht m hmN]) (hpos t ht m hmN)

/-- **Positivity** (paper §4.1, last sentence): if `d(i) < ∞` then `u_i(t) > 0` for `t > 0`. -/
theorem sol_pos (G : Graph V) (R : Reaction) (Sd : Seeds V) {γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → V → ℝ} (hu : IsSol G R γ Sd.χ u) {i : V} (hr : ∃ k, Reach G Sd.S k i) :
    ∀ t, 0 < t → 0 < u t i := by
  have h01 := sol_mem_Icc G R Sd hγ hu
  -- `E(t) = e^{ct} u_i(t)` with `c = γ δ_i + Lip f` is nondecreasing, with derivative
  -- `≥ e^{ct} γ Σ_j w_ij u_j(t)`.
  have key : ∀ i : V, ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => exp ((γ * G.deg i + R.lip) * t) * u t i)
        ((γ * G.deg i + R.lip) * exp ((γ * G.deg i + R.lip) * t) * u t i +
          exp ((γ * G.deg i + R.lip) * t) *
            (γ * ∑ j, G.w i j * (u t j - u t i) + R.f (u t i))) (Ici 0) t := by
    intro i t ht
    have h1 : HasDerivAt (fun t => exp ((γ * G.deg i + R.lip) * t))
        ((γ * G.deg i + R.lip) * exp ((γ * G.deg i + R.lip) * t)) t :=
      ((hasDerivAt_id t).const_mul (γ * G.deg i + R.lip)).exp.congr_deriv (by simp; ring)
    exact h1.hasDerivWithinAt.mul (hu.hasDerivWithinAt_comp i ht)
  have lower : ∀ i : V, ∀ t, 0 ≤ t →
      exp ((γ * G.deg i + R.lip) * t) * (γ * ∑ j, G.w i j * u t j) ≤
      (γ * G.deg i + R.lip) * exp ((γ * G.deg i + R.lip) * t) * u t i +
          exp ((γ * G.deg i + R.lip) * t) *
            (γ * ∑ j, G.w i j * (u t j - u t i) + R.f (u t i)) := by
    intro i t ht
    have hui := h01 t ht i
    have hf : -(R.lip : ℝ) * u t i ≤ R.f (u t i) := by
      have := R.f_lip.dist_le_mul (u t i) 0
      simp only [Real.dist_eq, R.f_zero, sub_zero] at this
      have := neg_abs_le (R.f (u t i))
      rw [abs_of_nonneg hui.1] at *
      nlinarith
    have hs : ∑ j, G.w i j * (u t j - u t i) = ∑ j, G.w i j * u t j - G.deg i * u t i := by
      unfold Graph.deg
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1; ext j; ring
    rw [hs]
    have he := exp_pos ((γ * G.deg i + R.lip) * t)
    have : 0 ≤ exp ((γ * G.deg i + R.lip) * t) * (R.lip * u t i + R.f (u t i)) :=
      mul_nonneg he.le (by linarith)
    nlinarith
  have hcont : ∀ i : V, ContinuousOn (fun t => exp ((γ * G.deg i + R.lip) * t) * u t i) (Ici 0) :=
    fun i t ht => (key i t ht).continuousWithinAt
  have hsum_nonneg : ∀ i : V, ∀ t, 0 ≤ t → 0 ≤ γ * ∑ j, G.w i j * u t j := fun i t ht =>
    mul_nonneg hγ.le (Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (h01 t ht j).1)
  obtain ⟨k, hk⟩ := hr
  induction k generalizing i with
  | zero =>
    have hs := (reach_zero_iff G Sd.S i).mp hk
    have hmono : MonotoneOn (fun t => exp ((γ * G.deg i + R.lip) * t) * u t i) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcont i) ?_ ?_
      · rw [interior_Ici]; intro t ht
        exact ((key i t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro t ht
        rw [((key i t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
        exact le_trans (mul_nonneg (exp_pos _).le (hsum_nonneg i t ht.le)) (lower i t ht.le)
    intro t ht
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
    simp only [mul_zero, exp_zero, one_mul] at this
    rw [hu.1] at this
    have hχ := Sd.pos i hs
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos ((γ * G.deg i + R.lip) * t)).le hneg
    linarith
  | succ k ih =>
    obtain ⟨j, hwj, hj⟩ := (reach_succ_iff G Sd.S k i).mp hk
    have hmono : StrictMonoOn (fun t => exp ((γ * G.deg i + R.lip) * t) * u t i) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hcont i) ?_
      rw [interior_Ici]; intro t ht
      rw [((key i t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      refine lt_of_lt_of_le (mul_pos (exp_pos _) ?_) (lower i t ht.le)
      refine mul_pos hγ (lt_of_lt_of_le (mul_pos hwj (ih hj t ht)) ?_)
      exact Finset.single_le_sum (f := fun j => G.w i j * u t j)
        (fun l _ => mul_nonneg (G.nonneg i l) (h01 t ht.le l).1) (Finset.mem_univ j)
    intro t ht
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
    simp only [mul_zero, exp_zero, one_mul] at this
    have h0 := (h01 0 le_rfl i).1
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos ((γ * G.deg i + R.lip) * t)).le hneg
    linarith

end FTD.Net
