# Lean 4 formalisation for the two FTD papers

Toolchain: leanprover/lean4:v4.38.0-rc2 (lean-toolchain). Mathlib pinned to commit
28937b8d861110361b10e1743d8059f5ce64e728 (lakefile.lean, lake-manifest.json).
Build: `lake build`, then `lake env lean AxiomCheck.lean`. Logs: build_log.txt, axioms_output.txt
(every listed result depends only on propext, Classical.choice, Quot.sound). No sorry, admit, axiom,
native_decide, unsafe, implemented_by or opaque anywhere.

## Paper 1, "Arrival times of misfolded-protein spread on brain networks"

Definitions (FTD/Model.lean): the network model (1), reactions satisfying (H), seeds, hop distance
(least k with a positive entry of W^k from a seed), path weights 𝒲_m and W^χ_m (chain sums
Σ_s a_s (W^d)_{ms}), seed amplitudes A_s, κ, h, c_d, arrival (first hitting) times, and the
right-hand sides of Theorems 1 and 2.

- `FTD.Net.theorem1` (FTD/Theorem1.lean): Theorem 1, for every region at finite hop distance.
- `FTD.Net.theorem1_unreached`: regions with d(m) = ∞ satisfy u_m ≡ 0.
- `FTD.Net.theorem2` (FTD/Theorem2.lean): Theorem 2 (linearised model).
- `FTD.Net.corollary3_full`: Corollary 3 for the actual arrival times, and divergence of the gap.
- `FTD.Prop4.prop4_value` (FTD/Prop4.lean): q_k(k−1) = c_k = k^{k−2}/(k−1)!;
  `FTD.Arrival.q_const`: q_k constant on [k−1, ∞).
- Lemmas 1–4 (FTD/LinearPhase.lean, FTD/ArrivalTimes.lean), Lemmas 5–6, constants from (H), κ and h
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
sentence of Lemma 4 as a separate lemma (used inside the induction), the remarks after Corollary 3
(arrival order; τ_m ≥ τ^lin_m for KPP reactions), and the extension to diagonal loss c_i ≥ δ_i
(paper 1 §1.2).

## Paper 2, "Whether and where"

The identifiability results below are formalised. The rest of paper 2 is proved on paper only (three
referee rounds and a fourth fresh pass); its dynamical parts need Perron–Frobenius, comparison and
persistence theory, which Mathlib does not yet provide in usable form.

- `FTD.lemma_II_1_1` (FTD/SeedIdentifiability.lean): Lemma II.1.1.
- `FTD.theorem_II_1_symm`, and the more general spectral form `FTD.theorem_II_1`
  (FTD/SeedIdentifiability.lean): Theorem II.1, for any real symmetric matrix and any filters positive
  at its eigenvalues; h(L) is defined through Mathlib's eigenbasis and `FTD.filt_eigvec`
  (FTD/Extras.lean) shows that it acts as h(μ) on every eigenvector with eigenvalue μ.
- FTD/Paper2.lean (namespace `FTD.Paper2.WGraph`): Laplacian of a connected weighted graph,
  `lap_ker` (ker L = span 1, proved), K_θ with `K_eq_exp` (K_θ = e^{−θL}),
  `corollary_II_1_3` (seed, amount and age from one snapshot), `theorem_II_2a_ode` (Theorem II.2(a) for
  any solutions of the two ODEs), `linSol_eq` and `linSol_exists` (the linear solution is
  e^{−γt}K_{βt}x(0), unique and existing), `theorem_II_2b`, `theorem_II_2c` (two scans; with clearance),
  `lemma_II_9_1` (strict positivity) and `theorem_II_9` (one snapshot, nonlinear model; each g_i is
  required to be C¹ on all of ℝ). `FTD.theorem_II_2a` (FTD/SeedIdentifiability.lean) is only the scaling
  identity (λβ)(T/λ) = βT for the snapshot formula and is not cited as Theorem II.2(a).
- Not formalised: all of Part I, Remark II.1.2, facts (F1) and (F3), the observation-model list after
  Theorem II.1, Theorems II.3–II.8, the model-H extension after Theorem II.9, Proposition II.10.

The hypotheses of each formalised statement are compared with the papers in the header and docstrings
of each file (FTD/Paper2.lean, FTD/SeedIdentifiability.lean, FTD/Theorem1.lean, …).
