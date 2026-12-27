/-
  Paper 1 ("Arrival times of misfolded-protein spread on brain networks"), work package W3(A):
  **Proposition 4 (the constant), value part.**

  Paper: q₁ ≡ 1 on [0,∞), q_{k+1}(σ) = ∫₀^{min(σ,k)} q_k; then q_k is constant on [k−1,∞) and
  q_k(k−1) = k^{k−2}/(k−1)! = c_k.  The paper cites Pitman–Stanley for the volume; here we give an
  independent proof.

  Lean indexing (from FTD/ArrivalTimes.lean): `q 0 = q₁`, `q (k+1) σ = ∫₀^{min σ (k+1)} q k`, so the
  paper's `q_k(k−1)` is `q (k-1) (k-1)` and the claim reads `q n n = cconst (n+1)` for all `n : ℕ`
  (`cconst` from FTD/Model.lean).  The constancy part is `FTD.Arrival.q_const` (restated for all `k`
  as `q_const'` below).

  Route (no Fubini, no polytope volumes):
  1. `q_closed`: a "first-violation" closed form on [0,∞):
       q k r = r^k/k! − Σ_{i<k} q_i(i) · (r−1−i)_+^{k−i}/(k−i)!,
     proved by induction on k directly from the recursion (integrate the closed form; on
     [k+1, r] the integrand q k is the constant q k k).
  2. Evaluating at r = k gives a triangular system for the diagonal values q i i.
  3. `abel`: Abel's identity x^n/n! = Σ_{i+j=n} P_i (x−1−i)^j/j! with P_i = (i+1)^i/(i+1)!,
     proved by differentiating in x (induction on n) and evaluating at x = 0, where it reduces to
     the vanishing of the (n+2)-nd forward difference of x^{n+1} (Mathlib `fwdDiff_iter_pow_eq_zero_of_lt`).
  4. Strong induction: q k k = P_k = (k+1)^{k−1}/k! = c_{k+1}.
-/
import FTD.Model
import FTD.ArrivalTimes
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Finset Real

namespace FTD.Prop4

lemma fd (n : ℕ) :
    ∑ k ∈ range (n + 3), (-1 : ℝ) ^ (n + 2 - k) * ((n + 2).choose k : ℝ) * (k : ℝ) ^ (n + 1) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (j := n + 1) (n := n + 2)
    (by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, mul_assoc] using h

/-- `P i = (i+1)^i/(i+1)! = (i+1)^{i-1}/i!`. -/
noncomputable def P (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ i / ((i + 1).factorial : ℝ)

lemma abel_zero (n : ℕ) :
    ∑ p ∈ antidiagonal (n + 1), P p.1 * (-1 - (p.1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ) = 0 := by
  have hF : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have key : ∀ p ∈ antidiagonal (n + 1),
      ((n + 2).factorial : ℝ) * (P p.1 * (-1 - (p.1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ))
        = (-1 : ℝ) ^ p.2 * ((n + 2).choose p.2 : ℝ) * ((p.1 : ℝ) + 1) ^ (n + 1) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    obtain ⟨i, j⟩ := p
    simp only at hp ⊢
    have hc := Nat.add_choose_mul_factorial_mul_factorial (i + 1) j
    rw [show i + 1 + j = n + 2 by omega] at hc
    have hc' : ((n + 2).factorial : ℝ) = ((n+2).choose j : ℝ) * ((i+1).factorial : ℝ)
        * (j.factorial : ℝ) := by exact_mod_cast hc.symm
    have h1 : (-1 - (i : ℝ)) = (-1) * ((i : ℝ) + 1) := by ring
    have hpow : ((i : ℝ) + 1) ^ (n + 1) = ((i : ℝ) + 1) ^ i * ((i : ℝ) + 1) ^ j := by
      rw [← pow_add, show i + j = n + 1 by omega]
    have hfi : (0 : ℝ) < ((i+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hfj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hc', P, h1, mul_pow, hpow]
    field_simp
  have hsum : ((n + 2).factorial : ℝ) *
      ∑ p ∈ antidiagonal (n + 1), P p.1 * (-1 - (p.1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ) = 0 := by
    rw [mul_sum, sum_congr rfl key, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h := fd n
    rw [sum_range_succ'] at h
    simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at h
    rw [← h]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have e1 : n + 2 - (k + 1) = n + 1 - k := by omega
    have e2 : (n + 2).choose (n + 1 - k) = (n + 2).choose (k + 1) := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ n + 2)]; congr 1; omega
    simp only [e1, e2]
    push_cast; ring
  rcases mul_eq_zero.1 hsum with h | h
  · exact absurd h hF.ne'
  · exact h


/-- Abel's identity (the case needed): `x^n/n! = Σ_{i+j=n} P_i (x−1−i)^j/j!` for all real `x`. -/
theorem abel (n : ℕ) (x : ℝ) :
    x ^ n / (n.factorial : ℝ)
      = ∑ p ∈ antidiagonal n, P p.1 * (x - 1 - (p.1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp [P]
  | succ n ih =>
    have hterm : ∀ (i j : ℕ) (x : ℝ), HasDerivAt
        (fun x : ℝ => P i * (x - 1 - (i : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ))
        (P i * (x - 1 - (i : ℝ)) ^ j / (j.factorial : ℝ)) x := by
      intro i j x
      have h1 : HasDerivAt (fun x : ℝ => x - 1 - (i : ℝ)) 1 x :=
        ((hasDerivAt_id x).sub_const 1).sub_const _
      have h2 := ((h1.pow (j + 1)).const_mul (P i)).div_const ((j + 1).factorial : ℝ)
      convert h2 using 1
      have hfj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      simp only [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have hxp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ))
        (x ^ n / (n.factorial : ℝ)) x := by
      intro x
      have h2 := (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)
      convert h2 using 1
      have hfn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      simp only [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    set D : ℝ → ℝ := fun x => x ^ (n + 1) / ((n + 1).factorial : ℝ)
      - ∑ p ∈ antidiagonal (n + 1), P p.1 * (x - 1 - (p.1 : ℝ)) ^ p.2 / (p.2.factorial : ℝ)
      with hD
    have hD' : D = fun x => x ^ (n + 1) / ((n + 1).factorial : ℝ)
        - (P (n + 1) * (x - 1 - ((n + 1 : ℕ) : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ)
          + ∑ p ∈ antidiagonal n,
              P p.1 * (x - 1 - (p.1 : ℝ)) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)) := by
      rw [hD]; funext x; rw [Nat.sum_antidiagonal_succ']
    have hderiv : ∀ x, HasDerivAt D 0 x := by
      intro x
      rw [hD']
      have hs := HasDerivAt.fun_sum (u := antidiagonal n)
        (A := fun p (x : ℝ) => P p.1 * (x - 1 - (p.1 : ℝ)) ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ))
        (fun p _ => hterm p.1 p.2 x)
      have := (hxp x).sub ((hasDerivAt_const x (P (n + 1) * (x - 1 - ((n + 1 : ℕ) : ℝ)) ^ 0
          / ((0 : ℕ).factorial : ℝ))).add hs)
      convert this using 1
      · funext y; simp
      · rw [ih x]; simp
    have hconst := is_const_of_deriv_eq_zero (fun x => (hderiv x).differentiableAt)
      (fun x => (hderiv x).deriv) x 0
    have h0 : D 0 = 0 := by
      rw [hD]
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, zero_div, zero_sub]
      have := abel_zero n
      rw [this, neg_zero]
    have : D x = 0 := hconst.trans h0
    rw [hD] at this
    linarith


open FTD.Arrival

lemma q_continuous : ∀ k, Continuous (q k)
  | 0 => by show Continuous fun _ : ℝ => (1 : ℝ); exact continuous_const
  | k + 1 => by
    show Continuous fun σ : ℝ => ∫ r in (0 : ℝ)..min σ ((k : ℝ) + 1), q k r
    exact (intervalIntegral.continuous_primitive
      (fun a b => (q_continuous k).intervalIntegrable a b) 0).comp
      (continuous_id.min continuous_const)

/-- `q_k` is constant on `[k−1, ∞)` (shifted: `q k` is constant on `[k, ∞)`), all `k`. -/
lemma q_const' (k : ℕ) {s : ℝ} (hs : (k : ℝ) ≤ s) : q k s = q k k := by
  cases k with
  | zero => rfl
  | succ k =>
    push_cast at hs ⊢
    exact q_const k hs

lemma integral_posPart_pow {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    ∫ s in (0 : ℝ)..r, (max (s - c) 0) ^ m / (m.factorial : ℝ)
      = (max (r - c) 0) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hcont : Continuous fun s : ℝ => (max (s - c) 0) ^ m / (m.factorial : ℝ) :=
    (((continuous_id.sub continuous_const).max continuous_const).pow m).div_const _
  have hzero : ∀ b, 0 ≤ b → b ≤ c →
      ∫ s in (0 : ℝ)..b, (max (s - c) 0) ^ m / (m.factorial : ℝ) = 0 := by
    intro b hb hbc
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le hb] at hs
      have : max (s - c) 0 = 0 := max_eq_right (by linarith [hs.2])
      simp [this, zero_pow (by omega : m ≠ 0)]
  by_cases hrc : r ≤ c
  · rw [hzero r hr hrc, max_eq_right (by linarith : r - c ≤ 0)]
    simp
  · rw [not_le] at hrc
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c r), hzero c hc le_rfl, zero_add]
    rw [intervalIntegral.integral_congr (g := fun s => (s - c) ^ m / (m.factorial : ℝ))]
    · rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
        (fun s => s ^ m), integral_pow, max_eq_left (by linarith : 0 ≤ r - c)]
      simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, sub_zero, Nat.factorial_succ]
      have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      push_cast
      field_simp
    · intro s hs
      rw [Set.uIcc_of_le hrc.le] at hs
      simp [max_eq_left (by linarith [hs.1] : 0 ≤ s - c)]

/-- The closed form ("first violation" decomposition) of `q k` on `[0,∞)`. -/
noncomputable def cf (k : ℕ) (r : ℝ) : ℝ :=
  r ^ k / (k.factorial : ℝ)
    - ∑ i ∈ range k, q i i * ((max (r - 1 - i) 0) ^ (k - i) / ((k - i).factorial : ℝ))

theorem q_closed (k : ℕ) : ∀ r : ℝ, 0 ≤ r → q k r = cf k r := by
  induction k with
  | zero => intro r _; simp [cf, q]
  | succ k ih =>
    have hcfc : ∀ i ∈ range k, Continuous fun s : ℝ =>
        q i i * ((max (s - 1 - i) 0) ^ (k - i) / ((k - i).factorial : ℝ)) := fun i _ =>
      continuous_const.mul
        ((((continuous_id.sub continuous_const).sub continuous_const).max
          continuous_const).pow _ |>.div_const _)
    have hI : ∀ r : ℝ, 0 ≤ r → ∫ s in (0 : ℝ)..r, q k s
        = r ^ (k + 1) / ((k + 1).factorial : ℝ)
          - ∑ i ∈ range k, q i i * ((max (r - 1 - i) 0) ^ (k + 1 - i)
              / ((k + 1 - i).factorial : ℝ)) := by
      intro r hr
      rw [intervalIntegral.integral_congr (g := cf k)]
      swap
      · intro s hs; rw [Set.uIcc_of_le hr] at hs; exact ih s hs.1
      unfold cf
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_finsetSum]
      · congr 1
        · rw [intervalIntegral.integral_div, integral_pow]
          have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
            zero_pow, sub_zero, Nat.factorial_succ]
          push_cast
          field_simp
        · refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [intervalIntegral.integral_const_mul]
          have hci : (0 : ℝ) ≤ 1 + i := by positivity
          have h1 := integral_posPart_pow (c := 1 + i) hci hr (m := k - i) (by omega)
          simp only [sub_sub] at h1 ⊢
          rw [h1, show k + 1 - i = k - i + 1 by omega]
      · intro i hi; exact (hcfc i hi).intervalIntegrable _ _
      · exact ((continuous_pow k).div_const _).intervalIntegrable _ _
      · exact (continuous_finsetSum _ hcfc).intervalIntegrable _ _
    intro r hr
    show (∫ s in (0 : ℝ)..min r ((k : ℝ) + 1), q k s) = cf (k + 1) r
    unfold cf
    rw [sum_range_succ, show k + 1 - k = 1 by omega]
    by_cases hrk : r ≤ (k : ℝ) + 1
    · rw [min_eq_left hrk, hI r hr, max_eq_right (by linarith : r - 1 - (k : ℝ) ≤ 0)]
      simp
    · rw [not_le] at hrk
      rw [min_eq_right hrk.le]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) + 1)
        ((q_continuous k).intervalIntegrable (μ := MeasureTheory.volume) 0 ((k : ℝ) + 1))
        ((q_continuous k).intervalIntegrable (μ := MeasureTheory.volume) ((k : ℝ) + 1) r)
      have htail : ∫ s in ((k : ℝ) + 1)..r, q k s = (r - ((k : ℝ) + 1)) * q k k := by
        rw [intervalIntegral.integral_congr (g := fun _ => q k k)]
        · simp
        · intro s hs
          rw [Set.uIcc_of_le hrk.le] at hs
          exact q_const' k (by linarith [hs.1])
      rw [hI r hr, htail] at hsplit
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ r - 1 - k)]
      have := hsplit
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      linarith

/-- **Proposition 4 (value), in terms of `P`.** `q_k(k−1) = P_{k-1}` (shifted: `q k k = P k`). -/
theorem q_diag_eq_P (k : ℕ) : q k k = P k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [q, P]
    have h1 := q_closed k k (Nat.cast_nonneg k)
    unfold cf at h1
    have habel := abel k k
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at habel
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at habel
    have hs : ∑ i ∈ range k, q i i * ((max ((k : ℝ) - 1 - i) 0) ^ (k - i)
          / ((k - i).factorial : ℝ))
        = ∑ i ∈ range k, P i * ((k : ℝ) - 1 - i) ^ (k - i) / ((k - i).factorial : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      rw [ih i hi, max_eq_left (by linarith)]
      ring
    rw [hs] at h1
    linarith


lemma P_eq_cconst (n : ℕ) : P n = FTD.Net.cconst (n + 1) := by
  have h : FTD.Net.cconst (n + 1) = FTD.Arrival.c (n + 1) := rfl
  rw [h, c_eq (by omega), P]
  have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring

/-- **Proposition 4 (value).** For every `k ≥ 1`, `q_k(k−1) = c_k = k^{k−2}/(k−1)!`.
In the shifted indexing of `FTD.Arrival.q` (`q 0 = q₁`): `q n n = c_{n+1}` for all `n`. -/
theorem prop4_value (n : ℕ) : q n n = FTD.Net.cconst (n + 1) := by
  rw [q_diag_eq_P, P_eq_cconst]

end FTD.Prop4
