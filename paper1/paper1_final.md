# Arrival times of misfolded-protein spread on brain networks: a sharp asymptotic law and the logarithmic delay missed by linearisation

Alan Okpechi Calderón · manuscript draft, 30 December 2026


## Abstract

Network Fisher–KPP models describe misfolded proteins such as TDP-43, tau and α-synuclein as growing in each brain region and moving along white-matter connections. We study the time τ\_m at which region m first reaches a fixed level θ, after seeding a set S of epicentres, in the limit of weak transport γ → 0. For any C^{1,1} monostable reaction f with f′(0) = α > 0, any finite network with nonnegative (possibly non-symmetric, in-degree Laplacian form) coupling, and L = log(1/γ), we prove, for every unseeded region m at finite hop distance d and every fixed level θ ∈ (0, 1),

τ\_m = (d/α)L − ((d−1)/α) log L − (1/α) log 𝒲\_m + h(θ) + ((d−1)/α) log α − (1/α) log c\_d + o(1),

where d is the hop distance from S to m, 𝒲\_m weights each shortest chain from S to m by the product of its couplings and by an amplitude A\_s of its seed, h(θ) is an explicit function of f and θ, and c\_d = d^{d−2}/(d−1)! is the volume of the Pitman–Stanley polytope Π\_{d−1}(1, …, 1). The linearised model gives −(d/α) log L at second order, so the linear prediction is too early by (1/α) log(dL/α) + O(1) = (1/α) log τ\_m + O(1). This is the network counterpart of Bramson's logarithmic delay; formally, as d grows, the log d terms of the two expansions have coefficients 3/(2α) and 1/(2α), as for the lattice equation on ℤ in the same weak-coupling limit. The leading term was known heuristically (Putra, Oliveri, Thompson and Goriely 2023) and the linear arrival time is a proved lower bound for an epidemic model (Armbruster, Holzer, Roselli and Underwood 2023). The second-order term and the constant are implicit in Putra et al.'s nonlinear approximation and, along a path, in the exact solution of an idealised saturating cascade by Brunet and Derrida (2015), but they were not extracted there. To our knowledge, the explicit law and its proof are new. Simulations agree, with residuals decaying roughly like (log L)/L. On a Human Connectome Project group connectome seeded at the first regions of pTDP-43 pathology in behavioural-variant frontotemporal dementia, the law tracks the full model where a heuristic two-step criterion is small: at transport 10⁻³ its largest error is 0.18 time units with the distributed (log-scaled) weights and 1.78 with raw streamline strengths (0.48 at 10⁻⁴), while the simulated linear model is too early by about 2.4 to 2.5 on average, as Corollary 3 predicts; and the predicted order correlates with post-mortem patterns II to IV of Brettschneider et al. (2014), pattern I being the seed set (Spearman 0.57 to 0.62 at the two densest thresholds, pair-level permutation p ≤ 0.002, weaker on sparser graphs). This ordering is shared by the linear law; on the full graph it reduces to ranking regions by their connection strength to the seeds, and at the 50%, 25% and 10% thresholds hop distance alone correlates as well or better (0.73 at the 50% threshold).

## 1. Introduction

### 1.1 Motivation

Frontotemporal lobar degeneration with TDP-43 inclusions (FTLD-TDP) is a major pathological form of frontotemporal dementia. Post-mortem mapping of phosphorylated TDP-43 in behavioural-variant frontotemporal dementia (bvFTD) suggests a sequence: orbitofrontal cortex, inferior frontal gyrus and amygdala first; then middle frontal and anterior cingulate cortex, insula, anteromedial temporal areas, the hippocampal formation and subcortical nuclei; then motor and parietal sensory cortex; and visual cortex only in the most advanced cases (Brettschneider et al. 2014). Patient-derived FTLD-TDP extracts seed TDP-43 pathology that spreads in mice (Porta et al. 2018). Together with similar evidence for tau and α-synuclein, this motivates network models in which a misfolded protein moves along white-matter tracts (Raj, Kuceyeski and Weiner 2012) and grows in each region (Fornari et al. 2019; Putra et al. 2023).

A basic quantitative question for such models is when each region becomes involved: if the model is seeded at an epicentre, which regions follow, in what order, and how far apart in time? This paper gives a sharp answer for the network Fisher–KPP model in the regime of weak transport, with proofs.

### 1.2 Model

Let V be a finite set of brain regions. Let w\_ij ≥ 0 (i ≠ j) be the coupling from region j to region i, w\_ii = 0, and δ\_i = Σ\_j w\_ij. We do not assume w\_ij = w\_ji. For γ > 0 the model is

u\_i′(t) = γ Σ\_j w\_ij (u\_j(t) − u\_i(t)) + f(u\_i(t)),  i ∈ V,  (1)

with u\_i(0) = χ\_i ∈ (0, 1] for i in a nonempty seed set S ⊂ V and u\_i(0) = 0 otherwise. Here u\_i ∈ [0, 1] is the misfolded load of region i relative to its carrying capacity, and γ measures transport relative to local growth. In (1) the flux into i from j is γw\_ij(u\_j − u\_i). For symmetric w this is mass-conserving transport. For non-symmetric w it is not: mass-conserving directed transport would replace δ\_iu\_i by (Σ\_k w\_ki)u\_i. Our proofs apply verbatim whenever the diagonal loss c\_i satisfies c\_i ≥ δ\_i (replace δ\_i by c\_i in the face condition and the positivity argument of §4.1, in Lemmas 1, 4, 5 and 6 and in Λ of §4.4, and δ̄ by max(1, max\_i c\_i)), because [0,1]^V is then still invariant. The case c\_i < δ\_i, where u\_i can exceed 1, is not covered. The reaction satisfies

(H) f ∈ C^{1,1}([0,1]), f(0) = f(1) = 0, f > 0 on (0, 1), α := f′(0) > 0.

Logistic growth f(u) = αu(1−u) is the standard choice (Fornari et al. 2019). (H) also allows reactions with f(u) > αu somewhere, which include reactions with pushed fronts on the line (for example u(1−u)(1+au) with a > 2). The heterodimer model of healthy and misfolded protein can be reduced to an equation of the form (1) by a quasi-steady approximation for healthy protein; our results apply to such a reduced equation, not to the two-species model, which is not cooperative.

For a region m the arrival time is τ\_m = inf{t ≥ 0 : u\_m(t) ≥ θ} for a fixed level θ ∈ (0, 1). The hop distance d(m) is the least k such that there is a chain s = j₀, j₁, …, j\_k = m with s ∈ S and w\_{j\_{l+1} j\_l} > 0 for each l (d(m) = ∞ if there is none). A chain of length d(m) from S never passes through a second seed, since that seed would give a shorter chain.

### 1.3 Prior work

Putra, Oliveri, Thompson and Goriely (2023) studied arrival times for network Fisher–KPP, motivated by neurodegeneration. They derived a linear estimate (argued to be a lower bound), a per-edge "Lambert time", and a nonlinear asymptotic approximation in which each region follows a logistic profile whose amplitude is driven by the nonlinear profile upstream, and compared them numerically on connectomes. That approximation has the staggered-saturation structure behind our result, and a reconstruction of it agrees numerically with model (1), and hence asymptotically with our law (Section 7.1 and Appendix A), but Putra et al. compute arrival times numerically and do not extract a small-transport expansion.

For an SIR metapopulation model, Chen, Holzer and Shapiro (2018) and Armbruster, Holzer, Roselli and Underwood (2023) derived the linear arrival time τ = (d/r)L − (d/r) log L + O(1) (r the net infection rate), formally, by keeping the leading term of the matrix exponential. Armbruster et al. proved that the hitting time of the full linearised system is a strict lower bound for the nonlinear arrival time (their Theorem 2.1) and noted that rigorous upper bounds remain open. Gautreau, Barrat and Barthélemy (2008) estimated epidemic arrival times by shortest paths in a metric of per-link logarithmic delays, and Iannelli et al. (2017) effective-distance estimates.

Brunet and Derrida (2015) solved exactly a lattice front equation in which each site grows exponentially, driven by the previous site, until it saturates at 1 and freezes. Restricted to the first n sites this is a saturating cascade on a directed path, and their exact relation between the initial data and the arrival times has an Abel–Goncharov structure. Solved numerically at small coupling, it agrees with our law along a path, constant included (Section 7.1 and Appendix A); Brunet and Derrida do not take that limit. Berestycki, Brunet and Derrida (2018) extend the method.

On infinite lattices and trees, Fisher–KPP fronts and spreading speeds are well understood: the existence and minimal speed of discrete travelling waves were established by Zinner, Harris and Hudson (1993), with the minimal speed equal to the linear one for KPP-type reactions; spreading on homogeneous trees is linearly determined for small diffusion (Hoffman and Holzer 2019); and the logarithmic delay found by Bramson (1978) for the continuous equation is proved on the lattice ℤ (Besse, Faye, Roquejoffre and Zhang 2023) and, more recently, on homogeneous trees under a condition on the parameters (Álvarez, Murillo-Arcila, Ponce and Pozo 2026, preprint). For the nonlinear model on finite networks we found no rigorous matching upper bound for arrival times and no explicit statement of the second-order term or the constant.

### 1.4 Contributions

1. Theorem 1 gives τ\_m up to o(1) for every region m at finite hop distance, for any reaction satisfying (H) and any nonnegative coupling (possibly non-symmetric, in-degree Laplacian form). The second-order coefficient is d − 1, not d.
2. Theorem 2 proves the linear expansion, with second-order coefficient d. Corollary 3 identifies the gap exactly: the linear prediction is too early by (1/α) log(dL/α) + O(1). This is the network form of the difference between Bramson's 3/2 and the linear 1/2 for the weak-coupling lattice: the gap is (1/α) log τ\_m + O(1), and, formally as d grows, the log d terms of the two expansions have coefficients 3/(2α) and 1/(2α) (Remark 3).
3. The constant contains c\_d = d^{d−2}/(d−1)!, the volume of the Pitman–Stanley polytope Π\_{d−1}(1, …, 1), which counts parking functions. It arises because each region's exponential phase is driven by the cumulative growth of its upstream neighbours, which saturate at staggered times.
4. The proof is elementary: an exact Duhamel identity, Gronwall estimates and an induction on hop distance, with no comparison functions beyond the invariance of [0,1]^V and no PDE regularity. Theorems 1 and 2 and Corollary 3 have been formalised in full in Lean 4 with Mathlib (Section 7.3).
5. On a public group connectome the law is accurate where an explicit two-hop criterion is small, the simulated gap between the nonlinear and linear models matches Corollary 3, and the predicted order correlates with the Brettschneider staging of bvFTD on the two densest graphs (an ordering shared by the linear law, and matched by hop distance alone on sparser graphs).

The author's earlier work on a tumour-invasion model (Okpechi Calderón, https://doi.org/10.5281/zenodo.25143698) motivated this study; no result of that work is used here.

## 2. Main results

Throughout, (H) holds, L = log(1/γ), and o(1) denotes a quantity tending to 0 as γ → 0 with the graph, f, S, (χ\_s) and θ fixed.

Notation from f. Let K := ½ Lip(f′) on [0,1], so |f(u) − αu| ≤ Ku² on [0,1]; since f(1) = 0, K ≥ α. Let c\_θ := inf\_{0<u≤θ} f(u)/u > 0. For u ∈ (0, 1) define

h(u) := (1/α) log u + κ(u),  κ(u) := ∫₀^u (1/f(v) − 1/(αv)) dv.

The integral converges because |1/f(v) − 1/(αv)| ≤ K/(αc\_θ) for 0 < v ≤ θ. Then h′ = 1/f, so h is the inverse of the solution Ψ of Ψ′ = f(Ψ) normalised by Ψ(t)e^{−αt} → 1 as t → −∞. For f(u) = u(1−u), h(u) = log(u/(1−u)).

Seed amplitudes. For s ∈ S let U\_s solve U\_s′ = f(U\_s), U\_s(0) = χ\_s, and A\_s := ∫₀^∞ e^{−αt} U\_s(t) dt ∈ (0, 1/α]. For f(u) = u(1−u) and χ\_s = ½, A\_s = log 2.

Path weights. For m with 1 ≤ d(m) < ∞ let P(m) = {j : w\_mj > 0, d(j) = d(m) − 1}. Set 𝒲\_s := A\_s for s ∈ S and recursively 𝒲\_m := Σ\_{j∈P(m)} w\_mj 𝒲\_j. Equivalently 𝒲\_m = Σ A\_s w\_{j₁ s} w\_{j₂ j₁} ⋯ w\_{m j\_{d−1}}, summed over all chains of length d = d(m) from S to m. Likewise W^χ\_m is the same sum with χ\_s in place of A\_s.

Constants. c\_d := d^{d−2}/(d−1)! for d ≥ 1, so c₁ = c₂ = 1, c₃ = 3/2, c₄ = 8/3, c₅ = 125/24.

**Theorem 1 (arrival times, nonlinear model).** Let m ∉ S with d = d(m) < ∞. As γ → 0,

τ\_m = (d/α) L − ((d−1)/α) log L − (1/α) log 𝒲\_m + h(θ) + ((d−1)/α) log α − (1/α) log c\_d + o(1).

Regions with d(m) = ∞ satisfy u\_m ≡ 0.

**Theorem 2 (arrival times, linearised model).** Let u^lin solve (1) with f(u) replaced by αu, and let τ^lin\_m be its first hitting time of θ. For m ∉ S with d = d(m) < ∞,

τ^lin\_m = (d/α) L − (d/α) log L − (d/α) log(d/α) + (1/α) log(θ d!/W^χ\_m) + o(1).

**Corollary 3 (the delay missed by linearisation).** For m ∉ S with d = d(m) < ∞,

τ\_m − τ^lin\_m = (1/α) log(dL/α) + κ(θ) + (1/α) log(W^χ\_m/𝒲\_m) + o(1) → ∞.

With a single seed s, W^χ\_m/𝒲\_m = χ\_s/A\_s. Theorem 1 alone implies that, for γ small, regions are reached in order of hop distance and, among regions at equal hop distance with distinct 𝒲\_m, in order of decreasing 𝒲\_m. By Corollary 3, the linear model predicts every arrival too early by a time that grows like (1/α) log log(1/γ). For KPP reactions (f(u) ≤ αu on [0,1]), comparison with the linear system, with f extended by 0 above 1, also gives τ\_m ≥ τ^lin\_m for every γ.

Proof of Corollary 3 from Theorems 1 and 2: subtract, and use −log c\_d + d log d − log d! = log d and h(θ) − (1/α) log θ = κ(θ). ∎

**Proposition 4 (the constant).** Define q₁ ≡ 1 on [0, ∞) and q\_{k+1}(σ) := ∫₀^{min(σ,k)} q\_k(r) dr. Then q\_k is constant on [k−1, ∞), and its value there is

q\_k(k−1) = vol{(r₁, …, r\_{k−1}) : 0 ≤ r₁ ≤ ⋯ ≤ r\_{k−1}, r\_j ≤ j for all j} = k^{k−2}/(k−1)! = c\_k.

Proof. Unwinding the recursion, q\_k(σ) for σ ≥ k−1 is the volume of the set of (r₁, …, r\_{k−1}) with 0 ≤ r\_j ≤ min(r\_{j+1}, j) for j < k−1 and r\_{k−1} ≤ k−1, which is the set displayed. With y\_j = r\_j − r\_{j−1} (r₀ = 0) it becomes Π\_n(1, …, 1) = {y ≥ 0 : y₁ + ⋯ + y\_j ≤ j for all j}, n = k−1, in the notation of Pitman and Stanley (2002). Their identity n! V\_n(a, b, …, b) = a(a + nb)^{n−1} (eq. (7) in the arXiv version, math/9908029) with a = b = 1 gives volume (n+1)^{n−1}/n!; (n+1)^{n−1} is the number of parking functions of length n (Konheim and Weiss 1966). ∎ We also checked q\_k(k−1) = c\_k in exact rational arithmetic for k ≤ 9.

### 2.1 Remarks

1. Why d − 1. In the linear model the seed grows like e^{αt}, so its neighbour is driven at its own growth rate and gains a resonant factor t ≈ L/α. In the nonlinear model the seed saturates after O(1) time and its neighbours lose that factor. Every later hop keeps its resonant factor, because each upstream region grows exponentially for a time of order L/α before it saturates. One log L is lost in total. Per-hop Lambert-W estimates charge every hop, including the first, about (1/α)(L − log L), which gives d. Section 3 shows how the staggered saturation times produce the polytope of Proposition 4.
2. Lattice limit (formal). Along a path with equal weights w, Theorem 1 gives increments τ\_{d+1} − τ\_d = (1/α)[L − log L + log(α/w) − log(c\_{d+1}/c\_d)] + o(1), and c\_{d+1}/c\_d = (1 + 1/d)^{d−1} → e. The limit (1/α)[L − log L + log(α/w) − 1] agrees with the small-γ expansion of 1/c\*(γ) for the lattice equation u\_i′ = γw(u\_{i+1} + u\_{i−1} − 2u\_i) + f(u\_i), whose linear spreading speed c\* = min\_{λ>0} [α + γw(e^λ + e^{−λ} − 2)]/λ satisfies 1/c\* = (1/α)[L − log L + log(α/w) − 1] + o(1). The two limits γ → 0 and d → ∞ are taken in different orders, so this is a formal match of expansions, not a theorem.
3. Bramson delay. Corollary 3 says τ\_m − τ^lin\_m = (1/α) log τ\_m + O(1), since τ\_m = (dL/α)(1 + o(1)). For the lattice equation on ℤ, the nonlinear front sits at c\*t − (3/(2λ\*)) log t + O(1) and the linear prediction at c\*t − (1/(2λ\*)) log t; the difference, (1/λ\*) log t in position, is (1/(λ\*c\*)) log t in time, and λ\*c\* = α + γw(e^{λ\*} + e^{−λ\*} − 2) → α as γ → 0 (Remark 2), so in the weak-coupling limit it is (1/α) log t. (For the continuous equation λ\*c\* = 2α, and the time coefficients are halved.) The finer structure matches too. By Stirling's formula, −(1/α) log c\_d = −d/α + (3/(2α)) log d + O(1), and in Theorem 2, (1/α) log d! − (d/α) log d = −d/α + (1/(2α)) log d + O(1). So, beyond terms linear in d, the nonlinear law carries (3/(2α)) log d and the linear law (1/(2α)) log d, the Bramson and linear coefficients of the weak-coupling lattice converted into time. This comparison is formal: it lets d → ∞ in expansions whose o(1) is not uniform in d. The absolute log L coefficients, −(d−1)/α and −d/α, are specific to the finite network in the regime γ → 0 at fixed d; what matches the weak-coupling lattice is their difference. Brunet and Derrida (2015, their Table 1) found a term (3/(2γ\_c v\_c)) ln n in arrival times for their cascade, with γ\_c and v\_c their critical decay rate and speed. Linear determinacy thus fails here as it does on the line and the lattice: not in the speed, but at the logarithmic order.
4. Non-uniformity. The o(1) in Theorem 1 depends on d, on the weights and on the seed sizes. On long paths the limits γ → 0 and d → ∞ do not commute, and a region fed through a very small seed, or through a weak direct edge with strong two-hop paths, needs smaller γ before the law is accurate (Section 6.2 gives a criterion).
5. Rates. We do not track a rate. A quantified version of the argument (with ε of order (log L)/L in Step 2 and η = L^{−1/2}) should give O(L^{−1/2}); we have not written it out. Numerically (Section 5) the error behaves like (log L)/L, consistent with |αs\_i/L − k| = O((log L)/L).
6. Directed and multi-seed. The proof uses neither symmetry of w nor a single seed. Seeds of different size enter only through A\_s inside 𝒲\_m.

## 3. Heuristic derivation and the polytope

Write E\_i(t) := e^{−αt} u\_i(t). While u\_i is small, E\_i′ ≈ γ e^{−αt} Σ\_j w\_ij u\_j, so E\_i is approximately γ Σ\_j w\_ij Z\_j with Z\_j(t) := ∫₀^t e^{−αr} u\_j(r) dr. For a seed, Z\_s(t) → A\_s. For a region at distance 1, E\_i ≈ γ Σ w\_is A\_s = γ𝒲\_i, so u\_i ≈ γ𝒲\_i e^{αt} until it saturates near t ≈ L/α; after that its contribution to Z\_i stops growing, because e^{−αt}u\_i ≤ e^{−αt}. So a region at distance 2 is driven by Z\_i(t) ≈ γ𝒲\_i min(t, L/α): the upstream linear phase, integrated up to its saturation time. In the time variable σ = αt/L, a region at distance k behaves like γ^k 𝒲 (L/α)^{k−1} q\_k(σ) e^{αt} for σ < k, where q\_k is obtained from q\_{k−1} by integrating up to σ but not beyond the saturation time k−1 of the upstream layer. That is the recursion of Proposition 4. At its own saturation time σ ≈ k the region has amplitude γ^k 𝒲\_m (L/α)^{k−1} c\_k, and the passage from small values to θ along Ψ adds h(θ) − (1/α) log(amplitude). This gives Theorem 1. Section 4 makes each step rigorous.

## 4. Proofs

### 4.1 Preliminaries

Extend f to ℝ by f(u) = f′(0)u for u < 0 and f(u) = f′(1)(u − 1) for u > 1; the extended vector field of (1) is globally Lipschitz and quasi-monotone (∂F\_i/∂u\_j = γw\_ij ≥ 0 for i ≠ j). On the face u\_i = 0 of [0,1]^V, u\_i′ = γ Σ\_j w\_ij u\_j ≥ 0; on the face u\_i = 1, u\_i′ = γ Σ\_j w\_ij(u\_j − 1) ≤ 0. So the field points weakly inward on each face of the closed convex set [0,1]^V, which is therefore positively invariant by Nagumo's theorem (equivalently, by the comparison theorem for quasi-monotone systems with the constant sub- and supersolutions 0 and 1), and solutions exist for all t ≥ 0. The regions with d = ∞ receive input only from each other, so u ≡ 0 there by uniqueness; this proves the last claim of Theorem 1. Conversely, u\_s > 0 for s ∈ S, and by induction on hop distance u\_i(t) > 0 for t > 0 whenever d(i) < ∞ (u\_i′ ≥ −(γδ\_i + K)u\_i + γw\_ij u\_j with u\_j > 0).

Fix the notation

g(u) := f(u) − αu (|g(u)| ≤ Ku²), β := Lip(f) on [0,1], δ̄ := max(1, max\_i δ\_i), D := max{d(i) : d(i) < ∞},

and for each region i and t ≥ 0

E\_i(t) := e^{−αt} u\_i(t),  Z\_i(t) := ∫₀^t E\_i(r) dr,  a\_i(t) := γ Σ\_j w\_ij Z\_j(t),  ρ\_i(t) := a\_i(t) e^{αt}.

Since Z\_j ≥ 0 is nondecreasing, a\_i is nondecreasing and ρ\_i is nondecreasing and continuous, with ρ\_i(0) = 0. If 1 ≤ d(i) < ∞, then a\_i(t) > 0 for t > 0, since some predecessor has u\_j > 0 on (0, t).

**Lemma 1 (exact Duhamel identity).** For every i and t ≥ 0,

E\_i(t) = E\_i(0) + a\_i(t) − γ δ\_i Z\_i(t) + ∫₀^t e^{−αr} g(u\_i(r)) dr.

Proof. (e^{−αt}u\_i)′ = e^{−αt}(u\_i′ − αu\_i) = e^{−αt}[γ Σ\_j w\_ij u\_j − γδ\_i u\_i + g(u\_i)]. Integrate. ∎

**Lemma 2 (upper bound).** Let i ∉ S and write X(t) := ∫₀^t u\_i(r) dr.
(a) E\_i(r) ≤ a\_i(r) e^{K X(r)} for all r ≥ 0.
(b) If ρ\_i(t) < α/(eK), then X(t) < e ρ\_i(t)/α, E\_i(r) ≤ e a\_i(t) for r ≤ t, and u\_i(t) ≤ ρ\_i(t) exp(eKρ\_i(t)/α) ≤ e ρ\_i(t).
(c) For all t ≥ 0, u\_i(t) ≤ c\_\* ρ\_i(t), where c\_\* := eK/α (≥ e).

Proof. (a) By Lemma 1 with E\_i(0) = 0, dropping −γδ\_iZ\_i ≤ 0 and using g(u) ≤ Ku², E\_i(r) ≤ a\_i(r) + K ∫₀^r u\_i E\_i. Gronwall's inequality with the nondecreasing a\_i gives (a).
(b) Fix t and set Y := ρ\_i(t)/α, so KY < 1/e. For r ≤ t, by (a), X(r) = ∫₀^r E\_i(r′)e^{αr′} dr′ ≤ a\_i(r) e^{KX(r)} e^{αr}/α ≤ Y e^{K X(r)}. The function φ(x) = x − Ye^{Kx} is concave with φ(0) < 0 and φ(eY) = eY − Ye^{KeY} > 0 since KeY < 1. Hence {x ≥ 0 : φ(x) ≤ 0} = [0, x₋] ∪ [x₊, ∞) with x₋ < eY < x₊. X is continuous with X(0) = 0 and X(r) lies in this set for every r ≤ t, so X(r) ≤ x₋ < eY. Then E\_i(r) ≤ a\_i(r)e^{KeY} ≤ e a\_i(t), and u\_i(t) = E\_i(t)e^{αt} ≤ ρ\_i(t)e^{KeY}.
(c) If ρ\_i(t) < α/(eK), use (b) and e ≤ c\_\*. Otherwise u\_i(t) ≤ 1 ≤ (eK/α) ρ\_i(t). ∎

**Lemma 3 (a priori bound).** There are constants M\_k (k = 0, …, D) and ε₀ > 0, depending only on w and f, such that for every i with 1 ≤ d(i) = k < ∞ and every t ≥ 0 with γ(1+t) ≤ ε₀,

u\_i(t) ≤ M\_k γ^k (1+t)^k e^{αt}.

Proof. Let b := 4c\_\*δ̄, M\_k := b^k and ε₀ := 1/(2b). Fix T′ with γ(1+T′) ≤ ε₀ and let t\* be the supremum of t ∈ [0, T′] such that the bound holds with strict inequality for all regions on [0, t]. At t = 0 the left side vanishes, so t\* > 0 by continuity. Suppose t\* < T′. On [0, t\*] the bound holds (not strictly), so for a region j with d(j) = ℓ ≥ 1, Z\_j(t) ≤ ∫₀^t M\_ℓ γ^ℓ(1+r)^ℓ dr ≤ M\_ℓ γ^ℓ (1+t)^{ℓ+1}/(ℓ+1); for a seed, Z\_s(t) ≤ min(t, 1/α) ≤ 1+t, the same formula with ℓ = 0 and M₀ = 1; and Z\_j = 0 if d(j) = ∞. Every j with w\_ij > 0 has d(j) ≥ d(i) − 1. Writing k = d(i) ≥ 1 and ε := γ(1+t) ≤ ε₀, and grouping in-neighbours by hop distance,

ρ\_i(t) ≤ γ e^{αt} δ\_i [M\_{k−1}γ^{k−1}(1+t)^k/k + Σ\_{ℓ=k}^{D} M\_ℓ γ^ℓ (1+t)^{ℓ+1}]
 ≤ δ̄ γ^k (1+t)^k e^{αt} [b^{k−1}/k + b^k ε Σ\_{p≥0} (bε)^p] ≤ δ̄ γ^k (1+t)^k e^{αt} [b^{k−1} + 2b^kε].

By Lemma 2(c), u\_i(t) ≤ c\_\*ρ\_i(t) ≤ (b/4)[b^{k−1} + 2b^kε] γ^k(1+t)^k e^{αt} ≤ ½ b^k γ^k (1+t)^k e^{αt}, using bε ≤ ½. So at t = t\* every region satisfies the bound strictly, and by continuity it holds strictly slightly beyond t\*, contradicting the definition of t\*. Hence t\* = T′. ∎

**Lemma 4 (linear phase).** Let i ∉ S with d(i) < ∞, η ∈ (0, η₁] with η₁ := α/(16e²K), and T > 0 with eγδ\_iT ≤ 1/8. Let s\_i := inf{t : u\_i(t) ≥ η} be the time u\_i first reaches η. Then for all t ∈ (0, min(s\_i, T)]:
(a) ρ\_i(t) ≤ 2η;
(b) 1 − C₁(η + γT) ≤ E\_i(t)/a\_i(t) ≤ 1 + C₁η, with C₁ := 2e²K/α + eδ\_i.
Moreover, if ρ\_i(t) > 2η for some t ≤ T, then s\_i < t; and if c\_\*ρ\_i(t) < η, then s\_i > t.

Proof. While ρ\_i < α/(eK), Lemma 1, Lemma 2(b) and |g| ≤ Ku² give

E\_i(t) ≥ a\_i(t) − γδ\_i Z\_i(t) − K ∫₀^t E\_i u\_i ≥ a\_i(t) − γδ\_i · t e a\_i(t) − K · e a\_i(t) · eρ\_i(t)/α,

using Z\_i(t) ≤ t sup\_{[0,t]}E\_i and ∫₀^t E\_iu\_i ≤ sup\_{[0,t]} E\_i · X(t). So

1 − (e²K/α) ρ\_i(t) − eγδ\_i t ≤ E\_i(t)/a\_i(t) ≤ exp(eKρ\_i(t)/α).  (2)

(a) If ρ\_i(t₁) = 2η at a first time t₁ ≤ min(s\_i, T), then (2) applies (2η < α/(eK)) and gives u\_i(t₁) = E\_i(t₁)e^{αt₁} ≥ 2η(1 − 1/8 − 1/8) > η, so s\_i < t₁, a contradiction. (b) follows from (a) and (2), using e^x ≤ 1 + 2x for x ≤ 1. The last two statements follow from (a) and Lemma 2(c). ∎

**Lemma 5 (the seeds).** For s ∈ S, sup\_{t≥0} |Z\_s(t) − B\_s(t)| → 0 as γ → 0, where B\_s(t) := ∫₀^t e^{−αr}U\_s(r) dr. Moreover 0 ≤ A\_s − B\_s(t) ≤ e^{−αt}/α.

Proof. u\_s′ = f(u\_s) + p(t) with |p| = γ|Σ\_j w\_sj(u\_j − u\_s)| ≤ γδ\_s, so |u\_s(t) − U\_s(t)| ≤ γδ\_s(e^{βt} − 1)/β. With T\_s := L/(2β), for all t,

|Z\_s(t) − B\_s(t)| ≤ ∫₀^{T\_s} e^{−αr}|u\_s − U\_s| dr + 2∫\_{T\_s}^∞ e^{−αr} dr ≤ (δ\_s/β) T\_s γ^{1/2} + (2/α) γ^{α/(2β)} → 0. ∎

**Lemma 6 (nonlinear phase).** Let i ∉ S with s\_i < ∞, 0 < η < θ, and γδ\_i ≤ c\_θ/2. Then u\_i is strictly increasing on [s\_i, τ\_i] and

|τ\_i − s\_i − h(θ) + h(η)| ≤ 2γδ\_i/(c\_θ² η).

Proof. For u\_i ∈ [η, θ], u\_i′ ≥ f(u\_i) − γδ\_iu\_i ≥ (c\_θ/2)u\_i > 0. Since u\_i(s\_i) = η < θ, u\_i increases on [s\_i, τ\_i] and τ\_i < ∞. Let φ(t) := h(u\_i(t)) − t there. Then φ′ = u\_i′/f(u\_i) − 1 = r\_i/f(u\_i) with r\_i := γ(Σ\_j w\_ij u\_j − δ\_i u\_i) ∈ [−γδ\_i, γδ\_i], so |φ′| ≤ γδ\_i/(c\_θ u\_i), and

∫\_{s\_i}^{τ\_i} dt/u\_i = ∫\_η^θ du/(u u′) ≤ ∫\_η^θ 2 du/(c\_θ u²) ≤ 2/(c\_θ η).

Hence |φ(τ\_i) − φ(s\_i)| ≤ 2γδ\_i/(c\_θ²η), and φ(τ\_i) = h(θ) − τ\_i, φ(s\_i) = h(η) − s\_i. ∎

Also |κ(η)| ≤ Kη/(αc\_θ) for η ≤ θ, so h(η) = (1/α) log η + O(η).

### 4.2 Induction on hop distance

Fix η = η\_γ := L^{−1/2} and T := (D + 1)L/α. For γ small enough, η ≤ min(η₁, θ/2), γ(1+T) ≤ ε₀, eγδ̄T ≤ 1/8, γδ̄ ≤ c\_θ/2, and γ/η → 0. All statements below hold for γ small enough.

For a region i with 1 ≤ d(i) = k < ∞ define the scale N\_i := γ^k 𝒲\_i (L/α)^{k−1} and the rescaled functions of the rescaled time σ = αt/L,

e\_i(σ) := E\_i(σL/α)/N\_i,  ζ\_i(σ) := Z\_i(σL/α)/(N\_i L/α) = ∫₀^σ e\_i(r) dr  (σ ≥ 0).

For a seed set ζ\_s(σ) := Z\_s(σL/α)/A\_s. By Lemma 5, for each ε > 0, sup\_{σ≥ε} |ζ\_s(σ) − 1| → 0, and ζ\_s ≤ 1/(αA\_s).

We prove by induction on k = 1, …, D the statement H(k): for every i with d(i) = k,

(i) αs\_i/L → k;
(ii) e\_i(σ) − q\_k(σ) → 0 uniformly on [0, αs\_i/L] if k ≥ 2, and uniformly on [ε, αs\_i/L] for each ε > 0 if k = 1; and e\_i is bounded on [0, αs\_i/L] uniformly in γ;
(iii) ζ\_i(σ) − q\_{k+1}(σ) → 0 uniformly on [0, ∞).

Fix k ≥ 1 and i with d(i) = k, and assume H(k′) for 1 ≤ k′ < k.

Step 1 (the drive). Split a\_i(t) = γ Σ\_{j∈P(i)} w\_ij Z\_j(t) + R\_i(t), where R\_i collects in-neighbours j with d(j) ≥ k (in-neighbours with d(j) = ∞ contribute 0). By Lemma 3, for t ≤ T, R\_i(t) ≤ γδ̄ Σ\_{ℓ≥k} M\_ℓ γ^ℓ (1+T)^{ℓ+1} = O(γ^{k+1}L^{k+1}), so R\_i(t)/N\_i = O(γL²) uniformly on [0, T]. For the predecessors: if k ≥ 2, γ w\_ij Z\_j(σL/α) = w\_ij γ N\_j (L/α) ζ\_j(σ) = N\_i (w\_ij 𝒲\_j/𝒲\_i) ζ\_j(σ); if k = 1, γ w\_is Z\_s = N\_i (w\_is A\_s/𝒲\_i) ζ\_s(σ). Since Σ\_{j∈P(i)} w\_ij𝒲\_j = 𝒲\_i, H(k−1)(iii) (or Lemma 5 if k = 1) gives

a\_i(σL/α)/N\_i − q\_k(σ) → 0 uniformly on [0, αT/L] if k ≥ 2, and on [ε, αT/L] if k = 1,  (3)

and a\_i(σL/α)/N\_i is bounded on [0, αT/L] uniformly in γ.

Step 2 (i). Let ε ∈ (0, ½). For t ≤ (k − ε)L/α, by the boundedness in (3), c\_\*ρ\_i(t) ≤ C N\_i e^{(k−ε)L} = C 𝒲\_i (L/α)^{k−1} γ^{ε} < η for γ small, so s\_i > (k−ε)L/α by Lemma 4. At t₊ := (k+ε)L/α ≤ T, (3) and q\_k(k+ε) = c\_k > 0 give ρ\_i(t₊) ≥ N\_i (c\_k/2) e^{(k+ε)L} = (c\_k/2)𝒲\_i (L/α)^{k−1} γ^{−ε} → ∞ > 2η, so s\_i < t₊ by Lemma 4. Hence αs\_i/L → k.

Step 3 (ii). For 0 < t ≤ s\_i (< T), Lemma 4(b) gives E\_i(t) = a\_i(t)(1 + O(η + γL)). Dividing by N\_i and using (3) and the boundedness gives (ii).

Step 4 (iii). For σ ≤ αs\_i/L, ζ\_i(σ) = ∫₀^σ e\_i, which by (ii) equals ∫₀^σ q\_k + o(1) uniformly. (For k = 1, split off [0, ε]: e\_i is bounded there by (ii), so both integrals are O(ε); then let ε → 0.) For σ > αs\_i/L add the tail

∫\_{αs\_i/L}^σ e\_i ≤ (α/(N\_i L)) ∫\_{s\_i}^∞ E\_i(t) dt ≤ (α/(N\_iL)) ∫\_{s\_i}^∞ e^{−αt} dt = e^{−αs\_i}/(N\_i L),

since u\_i ≤ 1. As u\_i(s\_i) = η, e^{−αs\_i} = E\_i(s\_i)/η = N\_i e\_i(αs\_i/L)/η ≤ C N\_i/η, so the tail is at most C/(ηL) = C L^{−1/2} → 0. Finally |∫₀^{min(σ,αs\_i/L)} q\_k − ∫₀^{min(σ,k)} q\_k| ≤ c\_k|αs\_i/L − k| → 0 by (i), and ∫₀^{min(σ,k)} q\_k = q\_{k+1}(σ). This proves (iii) and completes the induction.

### 4.3 Proof of Theorem 1

Let d(m) = k. By H(k)(i), (ii) and q\_k ≡ c\_k on [k−1, ∞), E\_m(s\_m) = N\_m(c\_k + o(1)). Since u\_m(s\_m) = η,

s\_m = (1/α)[log η − log E\_m(s\_m)] = (1/α)[log η − log N\_m − log c\_k] + o(1).

By Lemma 6 and h(η) = (1/α) log η + O(η),

τ\_m = s\_m + h(θ) − (1/α) log η + O(η) + O(γ/η) = h(θ) − (1/α) log N\_m − (1/α) log c\_k + o(1).

Substituting log N\_m = −kL + log 𝒲\_m + (k−1) log L − (k−1) log α gives Theorem 1. ∎

### 4.4 Proof of Theorem 2

Let Λ := diag(δ) − (w\_ij). Then u^lin(t) = e^{αt} e^{−γtΛ} u(0). For m at distance d and a seed s, every term of (e^{−γtΛ})\_{ms} = Σ\_n (−γt)^n (Λ^n)\_{ms}/n! with n < d(s, m) vanishes, because a product of n entries of Λ joining s to m must use at least d(s, m) off-diagonal entries; the term n = d(s, m) equals (γt)^n (W^n)\_{ms}/n!, where (W^n)\_{ms} is the sum of weight products along chains of length n. The tail of the series is bounded by Σ\_{n>d}(γt‖Λ‖)^n/n!. Hence, uniformly for γt ≤ 1,

u^lin\_m(t) = e^{αt} (γt)^d W^χ\_m (1 + O(γt))/d!.

For t ∈ [1, (d+1)L/α] this gives log u^lin\_m(t) = G(t) − dL + log(W^χ\_m/d!) + O(γL) with G(t) := αt + d log t strictly increasing, and u^lin\_m(t) < θ for t ≤ 1 when γ is small, while log u^lin\_m((d+1)L/α) → ∞; since G′ ≥ α, the first crossing differs from the root of G(t) = dL + log(θd!/W^χ\_m) by O(γL)/α. So the first hitting time satisfies G(τ^lin\_m) = dL + log(θ d!/W^χ\_m) + o(1). Then τ^lin\_m = (dL/α)(1 + o(1)), log τ^lin\_m = log(dL/α) + o(1), and solving ατ = dL − d log τ + log(θd!/W^χ\_m) + o(1) gives Theorem 2. ∎

## 5. Numerical verification

We integrated (1) in the variables ℓ\_i = log u\_i, which keeps values as small as e^{−5000} well conditioned, with an implicit Radau solver (relative tolerance 10⁻¹¹), starting at t₀ = 10⁻⁵ from the leading term of the series in Section 4.4, and located arrival times by event detection. The residual is τ\_m minus the right-hand side of Theorem 1 without o(1).

Path graph s–1–2–3–4–5, unit weights, f(u) = u(1−u), χ = θ = ½ (so h(θ) = 0, A = log 2):

| L | d = 1 | d = 2 | d = 3 | d = 4 | d = 5 |
|---|---|---|---|---|---|
| 100 | 0.0000 | 0.0082 | 0.0423 | 0.0850 | 0.1320 |
| 300 | 0.0000 | 0.0027 | 0.0164 | 0.0336 | 0.0524 |
| 1000 | 0.0000 | 0.0008 | 0.0057 | 0.0119 | 0.0186 |
| 3000 | 0.0000 | 0.0003 | 0.0021 | 0.0045 | 0.0071 |

The residuals decay roughly like (log L)/L at every hop distance d ≥ 2 (at d = 1 the residual is exponentially small). The terms −log c\_d for d = 4, 5 (−0.98 and −1.65) are much larger than the residuals, so the constant is tested directly; a wrong log L coefficient would show as a drift of order 1 across the table.

An 8-node graph with independent random weights in each direction, two shortest paths to several nodes and a one-way edge, seeded at one node, with four reactions:

| Reaction, (χ, θ) | max abs. residual, L = 100 | L = 1000 | L = 3000 |
|---|---|---|---|
| u(1−u), (0.5, 0.5) | 0.095 | 0.013 | 0.005 |
| u(1−u)(1+5u) (pushed on the line), (0.05, 0.9) | 0.033 | 0.007 | 0.003† |
| 2u(1−u²), α = 2, (0.9, 0.1) | 0.033 | 0.005 | 0.002 |
| u(1−u)(1 − 1.8u + 1.2u²) (non-convex), (0.5, 0.3) | 0.104 | 0.014 | 0.005 |

† Second solver (below); the Radau solver failed at this L.

For the linear model on the same graph, the residual of Theorem 2 was at most 0.22, 0.031 and 0.012 at L = 100, 1000, 3000. A second, separately written solver (backward differentiation in log variables, arrival times by root finding on the dense output) reproduced both tables to within 10⁻⁴ and completed the pushed case at L = 3000 (largest residual 0.003 over all d). With it we extended the path table to d = 6 and 7 (residuals 0.0098 and 0.0125 at L = 3000, 0.0034 and 0.0043 at L = 10⁴) and confirmed Theorem 1 on a 10-node directed graph in three further cases: two seeds of sizes 0.8 and 0.02 with logistic growth (largest residual 0.0055 at L = 3000; a node fed only by the small seed has residual 10⁻⁴, while using χ in place of A\_s would give −1.4); α = 0.5 with a pushed reaction and two seeds (0.0093); and α = 3 with a reaction exceeding αu (0.0012). Simulating the linear and nonlinear models together confirmed Corollary 3 directly.

## 6. Application: a group connectome and bvFTD staging

### 6.1 Data

We used the group-averaged structural connectivity matrix of the Human Connectome Project (Van Essen et al. 2013) distributed with the ENIGMA Toolbox (Larivière et al. 2021), on the Desikan–Killiany atlas (Desikan et al. 2006): 68 cortical and 14 subcortical regions and 1190 undirected edges. Its entries are log-transformed SIFT2-weighted streamline counts (0.14 to 12.6), with a distance-dependent group-consensus threshold applied by the toolbox; the base of the logarithm is not documented, and we take it to be e (base 10 would imply strengths above 10¹²; base 2 cannot be excluded, and the strength-weight results assume base e). We analysed two weightings: the entries as distributed ("log weights") and their exponentials ("strength weights", ratio of largest to smallest about 2.6 × 10⁵). In each case we divided by the mean weighted degree, so γ is transport per unit of mean degree relative to α = 1; normalised degrees still vary about tenfold between regions with log weights and about 26-fold with strength weights. The matrix as distributed has density 36%, after the group-level processing of the ENIGMA Toolbox, which we did not change.

We mapped the pTDP-43 patterns of Brettschneider et al. (2014, Results and Table 2) to atlas regions in both hemispheres. Pattern I: lateral and medial orbitofrontal cortex, pars orbitalis, triangularis and opercularis (inferior frontal gyrus), and amygdala; these twelve regions form the seed set S. Pattern II: rostral and caudal middle frontal, rostral and caudal anterior cingulate, entorhinal, temporal pole, parahippocampal, superior temporal, middle temporal and insular cortex, hippocampus, putamen, accumbens and thalamus (28 regions). Pattern III: precentral, postcentral and inferior parietal cortex (6). Pattern IV: pericalcarine, cuneus, lingual and lateral occipital cortex (8). The abstract of Brettschneider et al. says "superior and medial temporal gyri" while their Results and Table 2 name the middle temporal gyrus, which we follow. Caudal middle frontal cortex overlaps premotor area 6, which they place in pattern III; we keep it in pattern II. Brettschneider et al. name accumbens, putamen and claustrum (not in the atlas) as the striatal regions and transentorhinal/entorhinal cortex and the hippocampal formation as the anteromedial temporal regions; parahippocampal and temporal-pole cortex are our additions to the latter. Paracentral and superior frontal cortex, which also contain motor and premotor cortex, are left unstaged. Their visual-cortex involvement is concentrated in the neuritic subtype.

### 6.2 Accuracy of the law, and the gap of Corollary 3

We simulated (1) with logistic growth and χ\_s = θ = ½ (implicit Radau, relative tolerance 10⁻¹⁰, absolute 10⁻¹⁶), and the linear model through the eigendecomposition of the symmetric matrix diag(δ) − W (arrival times of both models located on uniform grids, of step at most 3.1 × 10⁻⁴ for the linear model and 1.6 × 10⁻⁴ for the full model), and compared the arrival times of the 70 unseeded regions (66 at hop distance 1, 4 at distance 2) with Theorems 1 and 2. As a heuristic indicator of when the asymptotic regime applies we use, for each region, ϱ\_m := γ (L/α) W^{(d+1)}\_m/W^{(d)}\_m, where W^{(k)}\_m = Σ\_{s∈S} χ\_s (W^k)\_{ms} sums weight products over walks of length k from S to m (for k = d these are the shortest chains). It compares the drive through walks one step longer than the shortest with the drive through the shortest ones, over the time L/α of one hop.

| γ | Theorem 1 vs full model: mean / max abs. error | Theorem 2 vs simulated linear model: mean / max abs. | Corollary 3 vs simulated gap: mean / max abs. | max ϱ\_m |
|---|---|---|---|---|
| Log weights, 10⁻¹ | −0.10 / 0.88 | −0.32 / 1.36 | +0.22 / 0.48 | 1.1 |
| 10⁻² | −0.04 / 0.25 | −0.10 / 0.61 | +0.07 / 0.48 | 0.23 |
| 10⁻³ | −0.01 / 0.18 | −0.03 / 0.36 | +0.02 / 0.43 | 0.034 |
| 10⁻⁴ | −0.01 / 0.14 | +0.01 / 0.29 | −0.01 / 0.39 | 0.005 |
| Strength weights, 10⁻¹ | −0.70 / 5.56 | −1.09 / 6.11 | +0.40 / 0.70 | 120 |
| 10⁻² | −0.31 / 3.66 | −0.54 / 4.08 | +0.22 / 0.60 | 24 |
| 10⁻³ | −0.11 / 1.78 | −0.27 / 2.22 | +0.16 / 0.50 | 3.6 |
| 10⁻⁴ | −0.03 / 0.48 | −0.15 / 0.98 | +0.12 / 0.50 | 0.49 |

Errors are simulated minus predicted times, in units of 1/α. The simulated gap τ\_m − τ^lin\_m (both models simulated) averaged 1.46, 2.00, 2.36 and 2.61 under log weights and 1.64, 2.16, 2.50 and 2.74 under strength weights at the four values of γ, so the linear model is too early by 1.5 to 2.7 time units, and Corollary 3 predicts this gap to within 0.4 on average at every γ tested. The largest per-region errors of Corollary 3 (0.39 to 0.70) shrink slowly, and not at all under strength weights between 10⁻³ and 10⁻⁴; there Theorem 2's largest error (0.98 at 10⁻⁴) is twice Theorem 1's (0.48). Where ϱ\_m is small, Theorem 1 is accurate. Its largest errors occur at regions with a weak direct edge to the seeds but strong two-step walks (the banks of the superior temporal sulcus in both hemispheres, right paracentral and left postcentral cortex under strength weights), and the size of the error is rank-correlated with ϱ\_m (Spearman 0.51 to 0.74 under log weights, 0.80 to 0.87 under strength weights, recomputed with a second solver that locates arrival times by root-finding, since at γ = 10⁻⁴ the grid quantises errors of order 10⁻³). The four regions at distance 2 have mean Theorem 1 errors of −0.28 to −0.09 (log weights) and −0.52 to −0.14 (strength weights). The weighting matters: with strength weights the dominant edges are so much stronger that γ must be about 10⁻⁴ before every region is in the asymptotic regime. Because most regions are one hop from the seeds, this comparison mainly tests the first-hop constant, the path weights and the gap of Corollary 3, and less the d − 1 coefficient, which Section 5 tests.

### 6.3 Predicted order against the post-mortem patterns

As γ → 0, Theorem 1 orders regions by hop distance from S and, within a hop distance, by decreasing 𝒲\_m. We compared this order with the pattern number of the 42 staged unseeded regions using Spearman's rank correlation. Left and right homologues share a pattern, so we permuted pattern labels between homologue pairs (21 units; 20,000 permutations), and we compared with all 38,760 bilaterally symmetric seed sets of six homologue pairs drawn from the 20 pairs outside patterns II to IV (the six pattern I pairs and 14 unstaged pairs). (Seed sets drawn without regard to hemisphere are a weaker null, because they cannot reproduce the left–right structure that the real, symmetric seed set has; against 2,000 of them the observed order was beaten at most twice at every threshold.) Hop distance depends on which weak edges are kept, so we report every threshold we tried (thresholding by weight rank gives the same graphs for both weightings; regions left unreachable are ranked last):

| Edges kept | ρ, hop distance only | ρ, predicted order (log / strength weights) | Pair-permutation p (log / strength) | Pair-permutation p, hop distance only | Symmetric seed sets with ρ ≥ observed (log / strength) |
|---|---|---|---|---|---|
| all (1190) | 0.26 | 0.57 / 0.61 | 0.002 / 0.002 | 0.19 | 1.6% / 0.37% |
| strongest 50% | 0.73 | 0.62 / 0.61 | 0.001 / 0.001 | 0.0006 | 0.92% / 0.43% |
| strongest 25% | 0.55 | 0.44 / 0.49 | 0.020 / 0.010 | 0.006 | 0.71% / 0.24% |
| strongest 15% (2 unreachable) | 0.32 | 0.38 / 0.38 | 0.046 / 0.046 | 0.08 | 0.57% / 0.65% |
| strongest 10% (4 unreachable) | 0.40 | 0.35 / 0.36 | 0.060 / 0.055 | 0.04 | 0.40% / 0.21% |

With all edges, every staged region but one is a single hop from the seeds, and the order comes from the path weights 𝒲\_m, that is, from the total connection weight to the seed regions (ρ = 0.57 / 0.61 for that ranking alone). At the 50% threshold all eight visual-cortex regions (pattern IV) are two hops away, as are 3 of the 28 pattern II regions; at 25%, six of eight are three hops away, but so are some pattern II regions (12 of 28 at two or more hops). At the 50%, 25% and 10% thresholds hop distance alone correlates at least as well as the full predicted order (at 50%: 0.73, pair-permutation p = 0.0006). With a Holm correction over the five thresholds, the two densest graphs remain significant at the 1% level (adjusted p ≤ 0.009); the 25% graph is significant at 5% only with strength weights (adjusted p = 0.03), and the two sparsest are not (0.09). The correction does not account for the two weightings or for testing hop distance separately. The mapping matters at sparser thresholds: moving caudal middle frontal cortex to pattern III (with or without adding paracentral cortex to it) changes the Spearman correlation of the predicted order to 0.52–0.62 at the two densest thresholds but lowers it to 0.35–0.41 at the 25% threshold, where with log weights it is no longer significant (pair-permutation p = 0.05). All permutation p-values are one-sided. Simulated arrival times of the full model at γ = 0.3 to 10⁻³ give a similar correlation to the γ → 0 order (0.53 to 0.62 with all edges). These comparisons are exploratory: 21 homologue pairs, four ordinal patterns, a hand-made mapping, a group connectome of healthy adults rather than patients', and a choice of threshold. They test only the ordering, which the linear and nonlinear laws share; the d − 1 versus d distinction concerns timing and cannot be tested with staging data.

## 7. Discussion

### 7.1 What is new, and what was implicit before

Theorem 1 is, to our knowledge, the first rigorous arrival-time asymptotics with matching upper and lower bounds, to o(1), for monostable reaction–diffusion on arbitrary finite weighted networks in the weak-transport limit, and the first explicit statement of its second-order term and constant. The structure was implicit in two earlier works, as numerical checks show (scripts check\_putra\_ansatz.py and check\_brunet\_derrida.py). A reconstruction of Putra et al.'s (2023) nonlinear approximation on the path test of Section 5 gives the same arrival times as model (1) to within 10⁻⁴ at L = 100 to 3000, which suggests that its small-transport expansion would yield the same law; Putra et al. did not carry it out. Brunet and Derrida's (2015) exact relation for a saturating cascade on a directed chain, solved in 200-digit arithmetic at small coupling, also reproduces the law along a path: the residuals for n ≤ 6 are at most 0.006 at L = 5000 (zero for n ≤ 2) and decay like those of Section 5. Their reaction is not smooth and they do not take that limit. What this paper adds is the closed form (with the Pitman–Stanley volume), its validity for every C^{1,1} monostable reaction and every finite weighted digraph, and the proof.

Theorem 2 is the rigorous form of the formal linear expansion of Chen, Holzer and Shapiro (2018) and Armbruster et al. (2023), in a different model. Corollary 3 says that the linear arrival time, a lower bound for KPP reactions, falls behind the true arrival time by an amount that tends to infinity as γ → 0, and gives that amount exactly: the network counterpart of Bramson's delay (Remark 3).

### 7.2 Limitations

1. Uniform growth. The proof needs the same linear rate α in every region (it appears to extend to region-dependent nonlinear parts with a common α, with h and A\_s computed region by region, but we have not written this out): the resonance that produces the log L factors comes from equal rates along a path. Region-dependent rates, one way selective vulnerability enters network models, change the second-order structure and are open.
2. Weak transport. The theorem is asymptotic as γ → 0. Section 6.2 shows that its accuracy on a real connectome depends on the weighting and is predicted by the criterion ϱ\_m; whether fitted parameters for TDP-43 lie in this regime is not known.
3. Model. Fisher–KPP is a scalar reduction of the heterodimer model. Clearance strong enough to stabilise the healthy state stops spread altogether, which is treated in a companion paper on clearance thresholds and seed recovery (in preparation). The analysis is deterministic and ignores atrophy feedback on the network.
4. Data. Section 6 uses a group connectome of healthy adults and a coarse post-mortem staging. A comparison with regional atrophy or TDP-43 PET in patients was not possible here.

### 7.3 Formalisation, data and code

The proof uses only the exact Duhamel identity, Gronwall's inequality, an induction over a finite graph and real-variable estimates, and it has been formalised in full in Lean 4 with Mathlib (Lean 4.38.0-rc2, Mathlib commit 28937b8; only the standard axioms propext, Classical.choice and Quot.sound). The formalisation covers Theorems 1 and 2 and Corollary 3 as stated, for every finite weighted digraph, every reaction satisfying (H) and every seed set, together with Lemmas 1 to 6 (the last sentence of Lemma 4 inside the induction), the induction of Section 4.2 (with H(k)(ii),(iii) proved on [ε, ·] for every ε > 0, which is all the proof uses), invariance and positivity, the value q_k(k−1) = c_k of Proposition 4 and the existence of solutions; a two-region logistic example shows that the hypotheses are satisfiable. Two choices differ in form from the text: the reaction is taken globally Lipschitz on ℝ (the linear extension of Section 4.1 is), and solutions enter the statements as hypotheses, with existence proved separately. The polytope interpretation of q_k(k−1) in Proposition 4 is not formalised; its value, which is what Theorem 1 uses, is. The consequences stated after Corollary 3 (arrival order; τ\_m ≥ τ^lin\_m for KPP reactions) and the extension to diagonal loss c\_i ≥ δ\_i in Section 1.2 are not formalised. The connectome used here is the copy distributed with the ENIGMA Toolbox; regional FTD atrophy maps were not analysed here (openly licensed group maps exist on Zenodo). The scripts (solvers, the checks of Section 5 and Appendix A, and the connectome analyses of Section 6), the Lean project and a script that downloads the connectome copy are at https://github.com/alan-okpechi-calderon/ftd-protein-spread-papers.

## Appendix A. Two earlier constructions that contain the law

A.1 Brunet–Derrida cascade. Brunet and Derrida (2015) study dh\_n/dt = a h\_{n−1} + h\_n while h\_n < 1, with h\_n frozen at 1 once it reaches 1, and step data h\_n(0) = 1 for n ≤ 0. Writing x\_n := e^{−t\_n} for the time t\_n at which site n reaches 1, their exact relation reduces for step data to x₁ = a/(1+a) and, for n ≥ 2, the triangular system Σ\_{m=1}^{n} x\_m (−a t\_m)^{n−m}/(n−m)! = 0, which we solved recursively for x\_n in 200-digit arithmetic (script check\_brunet\_derrida.py). With L = log(1/a), the residual t\_n − [nL − (n−1) log L − log c\_n] for n = 1, …, 6 was (0, 0, 0.054, 0.125, 0.206, 0.291) at L = 50, (0, 0, 0.0046, 0.0106, 0.0172, 0.0242) at L = 1000 and (0, 0, 0.0011, 0.0026, 0.0042, 0.0059) at L = 5000. This is Theorem 1 along a path with α = 1, unit weights, A = 1 and h(θ) = 0 (the seed is already saturated and the threshold is the saturation level).

A.2 Putra et al.'s nonlinear approximation. On the unit path with logistic growth (α = 1) we used our reconstruction of their ansatz (their Section 4), p\_i(t) = P\_i(t) e^t/(1 + P\_i(t)(e^t − 1)) for region i, with seed amplitude P₀ = ½ and P\_i′ = γ e^{−t} p\_{i−1}(t), and read arrival times off p\_i = ½ (script check\_putra\_ansatz.py; the diagonal loss −γδ\_i u\_i is dropped, as it affects arrival times by O(γL)). Its residuals against Theorem 1 were (0, 0.0082, 0.0423, 0.0850, 0.1320) at L = 100 and (0, 0.0003, 0.0021, 0.0045, 0.0071) at L = 3000, equal to four decimals to those of the full model (1) in Section 5 (at L = 1000 they agree to within 10⁻⁴).

## Data and acknowledgements

The group structural connectome used in Section 6 was obtained from the ENIGMA Toolbox (Larivière et al. 2021), which is distributed under the BSD 3-Clause licence and provides the matrix as derived from Human Connectome Project data (Van Essen et al. 2013). Data were provided in part by the Human Connectome Project, WU-Minn Consortium (Principal Investigators: David Van Essen and Kamil Ugurbil; 1U54MH091657) funded by the 16 NIH Institutes and Centers that support the NIH Blueprint for Neuroscience Research; and by the McDonnell Center for Systems Neuroscience at Washington University. The matrix is not redistributed with this paper; the code repository (https://github.com/alan-okpechi-calderon/ftd-protein-spread-papers) contains a script that downloads it from the ENIGMA Toolbox at a pinned commit, together with the code behind every number reported here.

## References

Álvarez E, Murillo-Arcila M, Ponce R, Pozo JC (2026). Logarithmic Bramson correction for Fisher–KPP equations on homogeneous trees. Preprint, arXiv:2609.33805.

Armbruster A, Holzer M, Roselli N, Underwood L (2023). Epidemic spreading on complex networks as front propagation into an unstable state. Bulletin of Mathematical Biology 85:4. doi:10.1007/s11538-022-01110-7. arXiv:2109.11985.

Berestycki J, Brunet É, Derrida B (2018). Exact solution and precise asymptotics of a Fisher–KPP type front. Journal of Physics A: Mathematical and Theoretical 51(3):035204. doi:10.1088/1751-8121/aa899f.

Besse C, Faye G, Roquejoffre J-M, Zhang M (2023). The logarithmic Bramson correction for Fisher–KPP equations on the lattice ℤ. Transactions of the American Mathematical Society 376(12):8553–8619. arXiv:2206.04358.

Bramson M (1978). Maximal displacement of branching Brownian motion. Communications on Pure and Applied Mathematics 31(5):531–581. doi:10.1002/cpa.3160310502.

Brettschneider J, Del Tredici K, Irwin DJ, et al. (2014). Sequential distribution of pTDP-43 pathology in behavioral variant frontotemporal dementia (bvFTD). Acta Neuropathologica 127(3):423–439. doi:10.1007/s00401-013-1238-y. Erratum (author list): Acta Neuropathologica 129(6):929 (2015), doi:10.1007/s00401-015-1428-x.

Brunet É, Derrida B (2015). An exactly solvable travelling wave equation in the Fisher–KPP class. Journal of Statistical Physics 161(4):801–820. doi:10.1007/s10955-015-1350-6. arXiv:1506.06559.

Chen LM, Holzer M, Shapiro A (2018). Estimating epidemic arrival times using linear spreading theory. Chaos 28(1):013105. doi:10.1063/1.5002009.

Desikan RS, Ségonne F, Fischl B, et al. (2006). An automated labeling system for subdividing the human cerebral cortex on MRI scans into gyral based regions of interest. NeuroImage 31:968–980. doi:10.1016/j.neuroimage.2006.01.021.

Fornari S, Schäfer A, Jucker M, Goriely A, Kuhl E (2019). Prion-like spreading of Alzheimer's disease within the brain's connectome. Journal of the Royal Society Interface 16(159):20190356. doi:10.1098/rsif.2019.0356.

Gautreau A, Barrat A, Barthélemy M (2008). Global disease spread: statistics and estimation of arrival times. Journal of Theoretical Biology 251:509–522. doi:10.1016/j.jtbi.2007.12.001.

Hoffman A, Holzer M (2019). Invasion fronts on graphs: the Fisher–KPP equation on homogeneous trees and Erdős–Rényi graphs. Discrete and Continuous Dynamical Systems B 24(2):671–694. doi:10.3934/dcdsb.2018202.

Iannelli F, Koher A, Brockmann D, Hövel P, Sokolov IM (2017). Effective distances for epidemics spreading on complex networks. Physical Review E 95:012313. doi:10.1103/PhysRevE.95.012313.

Konheim AG, Weiss B (1966). An occupancy discipline and applications. SIAM Journal on Applied Mathematics 14(6):1266–1274. doi:10.1137/0114101.

Larivière S, Paquola C, Park B-y, et al. (2021). The ENIGMA Toolbox: multiscale neural contextualization of multisite neuroimaging datasets. Nature Methods 18(7):698–700. doi:10.1038/s41592-021-01186-4.

Okpechi Calderón A. Tumour-invasion manuscript (Zenodo concept record; under revision). https://doi.org/10.5281/zenodo.25143698

Pitman J, Stanley RP (2002). A polytope related to empirical distributions, plane trees, parking functions, and the associahedron. Discrete & Computational Geometry 27:603–634. doi:10.1007/s00454-002-2776-6.

Porta S, Xu Y, Restrepo CR, et al. (2018). Patient-derived frontotemporal lobar degeneration brain extracts induce formation and spreading of TDP-43 pathology in vivo. Nature Communications 9:4220. doi:10.1038/s41467-018-06548-9.

Putra PS, Oliveri H, Thompson TB, Goriely A (2023). Front propagation and arrival times in networks with application to neurodegenerative diseases. SIAM Journal on Applied Mathematics 83(1):194–224. doi:10.1137/21M1467547.

Raj A, Kuceyeski A, Weiner M (2012). A network diffusion model of disease progression in dementia. Neuron 73(6):1204–1215. doi:10.1016/j.neuron.2011.12.040.

Van Essen DC, Smith SM, Barch DM, et al. (2013). The WU-Minn Human Connectome Project: an overview. NeuroImage 80:62–79. doi:10.1016/j.neuroimage.2013.05.041.

Zinner B, Harris G, Hudson W (1993). Traveling wavefronts for the discrete Fisher's equation. Journal of Differential Equations 105:46–62. doi:10.1006/jdeq.1993.1082.
