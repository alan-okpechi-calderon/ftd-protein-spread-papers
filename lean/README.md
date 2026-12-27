# Lean 4 formalisation of "Arrival times of misfolded-protein spread on brain networks"

This folder formalises paper 1 only. Paper 2 ("Whether and where") is not formalised here.

Toolchain: leanprover/lean4:v4.38.0-rc2 (lean-toolchain). Mathlib pinned to commit
28937b8d861110361b10e1743d8059f5ce64e728 (lakefile.lean, lake-manifest.json).
Build: `lake build`, then `lake env lean AxiomCheck.lean`. Logs: build_log.txt, axioms_output.txt
(every listed result depends only on propext, Classical.choice, Quot.sound). No sorry, admit, axiom,
native_decide, unsafe, implemented_by or opaque anywhere.

Definitions (FTD/Model.lean): the network model (1), reactions satisfying (H), seeds, hop distance
(least k with a positive entry of W^k from a seed), path weights 𝒲_m and W^χ_m (chain sums
Σ_s a_s (W^d)_{ms}), seed amplitudes A_s, κ, h, c_d, arrival (first hitting) times, and the
right-hand sides of Theorems 1 and 2.

Main results:
- `FTD.Net.theorem1` (FTD/Theorem1.lean): Theorem 1, for every region at finite hop distance.
- `FTD.Net.theorem1_unreached`: regions with d(m) = ∞ satisfy u_m ≡ 0.
- `FTD.Net.theorem2` (FTD/Theorem2.lean): Theorem 2 (linearised model).
- `FTD.Net.corollary3_full`: Corollary 3 for the actual arrival times, and divergence of the gap.
- `FTD.Prop4.prop4_value` (FTD/Prop4.lean): q_k(k−1) = c_k = k^{k−2}/(k−1)!;
  `FTD.Arrival.q_const`: q_k constant on [k−1, ∞).
- Lemmas 1–4 (FTD/ArrivalTimes.lean, FTD/LinearPhase.lean), Lemmas 5–6, constants from (H), κ and h
  (FTD/Seeds.lean), invariance of [0,1]^V, positivity, path-weight recursion (FTD/Basics.lean), the
  §4.2 induction H(k) (FTD/Induction.lean).
- Existence of solutions (`exists_seeds_and_sols`, FTD/Seeds.lean) and a concrete instance
  (FTD/Instance.lean: logistic growth, two regions) where Theorems 1, 2 and Corollary 3 hold with no
  remaining hypotheses, so the theorems are not vacuous.

Formalisation choices (documented in file headers): f : ℝ → ℝ is assumed globally Lipschitz (the
paper's linear extension outside [0,1] is; solutions stay in [0,1]); solutions enter as hypotheses
(`IsSol`, `IsLinSol`, `IsScalarSol`) and their existence is proved separately; K is any K ≥ α with
|f(u) − αu| ≤ Ku² (the paper's K is one); inside the induction, H(k)(ii),(iii) are proved on
[ε, αs_i/L] and [ε, αT/L] for every ε > 0, which is all the proof uses. Not formalised: the
polytope-volume interpretation of q_k(k−1) (only its value, which Theorem 1 uses), the "moreover"
sentence of Lemma 4 as a separate lemma (used inside the induction), the remarks after Corollary 3.
