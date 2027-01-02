# Whether and where: spectral thresholds and seed identifiability for network models of misfolded-protein spread

Alan Okpechi Calderón · manuscript draft, 30 December 2026

## Abstract

Network models of misfolded-protein spread in neurodegeneration, such as TDP-43 in frontotemporal dementia, are built on two linear operators on the connectome: the growth–transport matrix A = −ρL + diag(r), which decides whether a seed of misfolded protein grows, and the heat kernel e^{−θL}, which describes how a seed is smeared out by transport. We prove results about both. Part I: on any connected network, every seed dies out if the top eigenvalue λ₀ of A is at most 0 and every seed takes hold otherwise, for a network Fisher–KPP model with region-dependent conversion, clearance and saturation; the corresponding threshold dichotomy (extinction versus uniform persistence) for the heterodimer model with transported healthy protein follows from an epidemic patch theorem of Li and Shuai (2009). New, as far as we found: extra clearance confined to a set S of regions can stop spread only if the untreated remainder, with S acting as a perfect sink, is subcritical on its own, and then the smallest sufficient dose is δ̄\*(S) = λ\_max(A\_SS + ρ²W\_SN(−A\_NN)⁻¹W\_NS), with two-sided bounds; and explicit two-sided bounds on how much uneven net growth raises the threshold. Part II: for linear network diffusion, one noiseless whole-brain snapshot identifies the seed region for any positive spectral filter, with unknown time, rate, clearance and amount; two snapshots a known time apart give the onset. With noise and known diffusion age θ, the noise level that can be tolerated (pairwise-sharp) decays like e^{−θμ₂} for a seed whose Fiedler value is shared by no other region (μ₂ simple); with unknown onset, the side of the Fiedler cut stays recoverable at that rate, while two seeds on the same side are separated only at rate μ₃, and extra scans do not repair this. Atrophy maps with known elapsed time and rate lose the seed only algebraically. On a Human Connectome Project group connectome, the Fiedler cut is the hemispheric split (exactly with streamline strengths recovered by inverting the natural-log scaling, for 69 of 82 regions with log-scaled weights), and a right insula and a left temporal-pole seed (typical bvFTD and semantic-variant epicentres) are better separated than right insula versus right temporal pole or left insula versus left temporal pole at the diffusion ages computed, although the gap between the two rates is small; and, with uniform net growth, stopping spread by treating only the twelve earliest-affected regions of behavioural-variant frontotemporal dementia requires net growth below 5 to 11% of the rate at which an average region exports protein.

## 1. Introduction

Misfolded TDP-43, tau and α-synuclein appear to spread between connected brain regions, and network models describe this spread by local growth and clearance in each region plus transport along white-matter connections (Raj, Kuceyeski and Weiner 2012; Fornari et al. 2019). Two questions about such models are clinically natural and mathematically sharp. Whether: given regional conversion and clearance rates, does a small seed die out or spread, and how much extra clearance, applied where, would stop it? Where: given one or a few whole-brain maps of pathology, can the region where spread started be recovered, and how robustly?

Both questions are governed by linear operators built from the connectome's graph Laplacian L. Whether a seed spreads is decided by the top eigenvalue of A = −ρL + diag(r), where ρ is the transport rate and r\_i the net local growth rate (conversion minus clearance) in region i. Where it started is encoded in the heat kernel e^{−θL} applied to the seed, and its recoverability depends on the spectrum of L. Part I (Section 2) treats the first question, Part II (Section 3) the second, and Section 4 evaluates the key quantities on a public group connectome. A companion paper (Okpechi Calderón, arrival times, in preparation) treats a third question, when each region is reached once spread is under way.

Notation common to both parts. The network is a connected weighted undirected graph on n ≥ 2 regions with weights w\_ij = w\_ji ≥ 0, w\_ii = 0, weighted degrees d\_i = Σ\_j w\_ij, D = diag(d\_i), W = (w\_ij) and L = D − W. L is symmetric positive semidefinite, its kernel is spanned by the all-ones vector 1, and its eigenvalues are 0 = μ₁ < μ₂ ≤ μ₃ ≤ ⋯ (in Part II, distinct eigenvalues). Each part restates the further notation it uses; theorem numbers carry the part number (Theorem I.3, Theorem II.4).

## 2. Part I: when clearance wins, a sharp threshold for spread

On any connected brain network, whether a seed of misfolded protein dies out or spreads is decided by one number: the top eigenvalue λ₀ of the matrix A = −ρL + diag(r), where L is the connectome's graph Laplacian, ρ the transport rate, and r\_i the local conversion rate minus the local clearance rate in region i. If λ₀ ≤ 0, every seed dies out, whatever its size or where it starts. If λ₀ > 0, every seed, however small, takes hold. The new result here is the drug-dose theorem (Theorem I.3): extra clearance confined to a set S of regions can stop spread only if the untreated rest of the brain, with S acting as a perfect sink, is subcritical on its own, and then the smallest sufficient dose has an exact closed form. A second new result (Theorem I.4) gives explicit two-sided bounds on how much uneven net growth (conversion minus clearance; this is uneven clearance when conversion is the same everywhere) raises the threshold. For fast transport the cost is a resistance-weighted variance, dominated by unevenness that varies slowly across the network, such as a poorly cleared peripheral module.

### Results at a glance

| Result | What it says | Status |
| --- | --- | --- |
| Theorem I.1 (Fisher-KPP model) | Extinction of every seed iff λ₀ ≤ 0; otherwise convergence to one fixed disease pattern | Known principle, proof given in full |
| Theorem I.2 (heterodimer model) | Extinction iff λ\_H ≤ 0; otherwise the toxic load persists in every region | Known (Li and Shuai 2009, in epidemic language); translated, reproved with explicit decay rate |
| Theorem I.3 (drug dose) | Uniform dose λ₀; exact dose and feasibility test for clearance confined to chosen regions; two-sided bounds | Targeted-dose formula and feasibility test new as far as we found; convexity part known |
| Theorem I.4 (transport, uneven clearance) | Faster transport protects; unevenness of net growth raises the threshold, with explicit two-sided bounds and first-order term | Monotonicity, convexity and limits known; two-sided bounds new as far as we found; first-order term is standard perturbation theory, written here in effective-resistance form |
| Theorem I.5 (slowing vs stopping) | A dose below λ₀ lowers the final load only linearly; near threshold the load takes the shape of the top eigenvector | Standard bifurcation result, with a bound on the transverse part in terms of the spectral gap |

### Setting

**Network.** n ≥ 2 regions with symmetric weights w\_ij ≥ 0 (w\_ii = 0), connected. D = diag(d\_i) with d\_i = Σ\_j w\_ij, and L = D − W. L is symmetric positive semidefinite, its kernel is spanned by the all-ones vector 1, and its second-smallest eigenvalue μ₂ is positive. Transport rate ρ > 0.

**Matrix facts used.** A matrix is Metzler if its off-diagonal entries are ≥ 0. For a symmetric, irreducible, Metzler matrix M (Perron-Frobenius): its largest eigenvalue λ\_max(M) is simple, has an eigenvector with all entries positive, is the only eigenvalue with a positive eigenvector, and strictly increases when any diagonal entry increases; also e^{tM} has all entries positive for t > 0. Vector orders: u ≤ v componentwise, u ≪ v strictly in every entry.

**Threshold matrix.** A = −ρL + diag(r) is symmetric, Metzler and irreducible. λ₀ = λ\_max(A), and φ ≫ 0 is its unit top eigenvector.

**Model K (network Fisher-KPP with regional clearance).** For each region i,


$$q_i' = -\rho (Lq)_i + a_i q_i - \kappa_i q_i - b_i q_i^2 ,$$


with conversion a\_i > 0, clearance κ\_i ≥ 0, saturation b\_i > 0, and r\_i = a\_i − κ\_i. This is the connectome Fisher-KPP model used by Fornari, Schäfer, Jucker, Goriely and Kuhl (2019), with clearance written out and every rate allowed to differ by region.

**Model H (heterodimer with regional rates).** With ∘ the entrywise product, p healthy and q misfolded protein,


$$p' = -\rho_p L p + k_0 - k_1\circ p - k_2\circ p\circ q, \qquad q' = -\rho L q - k_3\circ q + k_2\circ p\circ q,$$


with all k vectors ≫ 0 (production, healthy clearance, conversion, misfolded clearance) and ρ\_p ≥ 0. The healthy state is (p\*, 0) with p\* = (ρ\_p L + diag k₁)⁻¹ k₀ ≫ 0, and the threshold matrix is A\_H = −ρL + diag(k₂∘p\* − k₃), with λ\_H = λ\_max(A\_H). With constant coefficients p\* = (k₀/k₁)1 and λ\_H = k₀k₂/k₁ − k₃, which is the critical clearance k₃ = k₀k₂/k₁ obtained by linear stability analysis of the homogeneous model (Thompson, Chaggar, Kuhl and Goriely 2020; Alexandersen, Goriely and Bick 2024); the same combination appears as the growth rate α = k₀k₂/k₁ − k₃ of Fornari et al.'s reduced model.

**Basic facts for both models.** The nonnegative cone is forward invariant by the quasi-positivity criterion (at q\_i = 0, q\_i' = ρΣ\_j w\_ij q\_j ≥ 0; at p\_i = 0, p\_i' ≥ k₀,ᵢ > 0). Solutions exist for all t ≥ 0 because of the bounds proved below.

**Positivity lemma.** If q(s) ≥ 0 and q(s) ≠ 0, then q(t) ≫ 0 for all t > s. In model H, q' ≥ (−ρL − diag k₃)q, so q(t) ≥ e^{(t−s)(−ρL − diag k₃)} q(s) ≫ 0. In model K the same holds with −ρL + diag(r) − M·diag(b), where M bounds q (Theorem I.1).

### Theorem I.1: threshold for model K

Let q(0) ≥ 0.

1. If λ₀ < 0, then |q(t)| ≤ e^{λ₀t}|q(0)| (Euclidean norm).
2. If λ₀ = 0, then q(t) → 0.
3. If λ₀ > 0, there is exactly one nonzero equilibrium q\* in the nonnegative cone, it satisfies q\* ≫ 0, and q(t) → q\* whenever q(0) ≠ 0.

There is no seed-size threshold in this model: the tipping point lies in the rates, not in the size of the seed.

**Proof.** Bound: take M ≥ max\_i max(r\_i, 0)/b\_i and M ≥ max\_i q\_i(0). Since L1 = 0, A(M1) − b∘(M1)² = M(r − bM) ≤ 0, so M1 is a supersolution. Model K is cooperative (its Jacobian is Metzler), so by Kamke comparison q(t) ≤ M1 for all t ≥ 0.

(1) d/dt |q|²/2 = qᵀAq − Σ\_i b\_i q\_i³ ≤ λ₀|q|², because q ≥ 0 and qᵀAq ≤ λ₀|q|².

(2) Let V = φᵀq ≥ 0. As A is symmetric, φᵀA = λ₀φᵀ = 0, so V' = −Σ\_i φ\_i b\_i q\_i² ≤ 0. So V decreases to a limit and the integral of Σ\_i φ\_i b\_i q\_i² over [0, ∞) is at most V(0). The integrand is nonnegative and uniformly continuous (q and q' are bounded), so by Barbalat's lemma it tends to 0, and q(t) → 0.

(3) For small ε > 0, A(εφ) − b∘(εφ)² = ε(λ₀φ − εb∘φ²) ≫ 0, so εφ is a strict subsolution. For a cooperative system the solution from a subsolution x₀ is nondecreasing: x(h) ≥ x₀ for h > 0 by comparison with the constant subsolution x₀, and then x(t + h) ≥ x(t) because the flow preserves order. Likewise solutions from supersolutions are nonincreasing. Bounded monotone solutions converge to equilibria.

Any equilibrium u ≫ 0 satisfies (A − diag(b∘u))u = 0, so 0 is the top eigenvalue of the irreducible Metzler matrix A − diag(b∘u). Ordered equilibria coincide: if u ≤ v are equilibria ≫ 0 with u ≠ v, then A − diag(b∘v) ≤ A − diag(b∘u) with a strict drop in some diagonal entry, so 0 = λ\_max(A − diag(b∘v)) < λ\_max(A − diag(b∘u)) = 0, a contradiction. For any two equilibria u, v ≫ 0, pick ε small with εφ a strict subsolution, εφ ≤ u and εφ ≤ v. The solution from εφ increases to an equilibrium q₋ ≥ εφ ≫ 0 and stays below the stationary solutions u and v, so q₋ = u = v. This proves existence (q₋) and uniqueness of q\*. Every nonzero equilibrium u ≥ 0 is ≫ 0, because e^{t(A − diag(b∘u))} has positive entries and fixes u.

Convergence: if q(0) ≠ 0, then q(1) ≫ 0 by the positivity lemma. Choose ε with εφ a strict subsolution and εφ ≤ q(1), and M' with M'1 a supersolution and q(1) ≤ M'1. By comparison q(t + 1) lies between the solution from εφ, which increases to q\*, and the solution from M'1, which decreases to an equilibrium that is ≥ q₋ ≫ 0 and therefore equals q\*. ∎

Below threshold the misfolded load decays at rate at least |λ₀|. The dichotomy itself is the classical threshold theorem for cooperative, irreducible, strictly sublinear systems (Smith 1995; Zhao 2017).

### Theorem I.2: threshold for the heterodimer model H

Let p(0), q(0) ≥ 0.

1. If λ\_H ≤ 0, then q(t) → 0 and p(t) → p\*. If λ\_H < 0 the decay of q is exponential at rate |λ\_H|.
2. If λ\_H > 0, the healthy state is unstable and the misfolded load persists uniformly: there is η > 0, the same for all initial data, with lim inf min\_i q\_i(t) ≥ η whenever q(0) ≠ 0. A toxic equilibrium with p, q ≫ 0 exists.
3. If in addition ρ\_p = 0 (healthy protein is not transported), the toxic equilibrium is unique and attracts every solution with q(0) ≠ 0.

**Credit.** Model H is the S–I epidemic patch model with recruitment and bilinear incidence: healthy protein p plays the susceptibles, misfolded q the infectives, with k₀ = recruitment, k₁ = susceptible death rate, k₂ = transmission, k₃ = removal rate, and −ρ\_pL, −ρL the travel terms. Li and Shuai (2009, Theorem 3.1, Proposition 3.2 and Theorem 4.1) prove parts 1–3, apart from the explicit decay rate, for that model (see also Wang and Zhao 2004) with general, not necessarily symmetric, travel matrices, in terms of the reproduction number R₀. Their model has constant recruitment, bilinear incidence and irreducible infective travel, as model H does (−ρL is irreducible because the network is connected); their Theorem 4.1, which gives part 3, covers the case of no susceptible travel, which is ρ\_p = 0 here; by van den Driessche and Watmough (2002), R₀ ≤ 1 exactly when λ\_max(F − V) = λ\_H ≤ 0, with F = diag(k₂∘p\*) and V = ρL + diag k₃. To our knowledge this has not been used in the neurodegeneration literature, where the critical clearance has so far been found by linear stability analysis with uniform rates. Parts 1 and 2 are reproved below for the symmetric case, because the proof is short and gives explicit rates.

**Proof of parts 1 and 2.** Step 1 (healthy protein bounded by p\*). Let B = ρ\_pL + diag k₁ and w = p − p\*. Then w' = −Bw − k₂∘p∘q ≤ −Bw. As −B is Metzler, w(t) ≤ e^{−tB}w(0) ≤ e^{−tB}w(0)⁺, whose norm is at most e^{−μt}|w(0)⁺| with μ = min\_i k₁,ᵢ, since B is symmetric with smallest eigenvalue ≥ μ. So p(t) ≤ p\* + Ce^{−μt}1 with C = |w(0)⁺|.

Step 2 (dissipativity). S = 1ᵀ(p + q) satisfies S' = 1ᵀk₀ − k₁ᵀp − k₃ᵀq ≤ 1ᵀk₀ − mS with m = min(min k₁, min k₃), because 1ᵀL = 0. So S(t) ≤ S(0)e^{−mt} + 1ᵀk₀/m: solutions are bounded and enter a fixed compact set.

Step 3 (λ\_H < 0). q' = A\_H q + k₂∘(p − p\*)∘q, so with K = max\_i k₂,ᵢ, d/dt |q|²/2 ≤ (λ\_H + KCe^{−μt})|q|², and |q(t)| ≤ |q(0)|exp(λ\_H t + KC/μ). Then w' = −Bw − k₂∘p∘q with q → 0 exponentially and p bounded, so w → 0.

Step 4 (λ\_H = 0). Let φ ≫ 0 be the top eigenvector of A\_H and V = φᵀq. Then V' = Σ\_i φ\_i k₂,ᵢ(p\_i − p\*\_i)q\_i ≤ KCe^{−μt}V, so V(t)exp(−KC(1 − e^{−μt})/μ) is nonincreasing and V(t) → V∞ ≥ 0. Suppose V∞ > 0. The omega-limit set of the bounded solution is nonempty, compact and invariant, and on it V = V∞ and p ≤ p\*. Along any full orbit (P, Q) in it, V' = 0, and each term φ\_i k₂,ᵢ(P\_i − p\*\_i)Q\_i is ≤ 0, so (P\_i − p\*\_i)Q\_i = 0 for all i and t. Since V∞ > 0, Q(t) ≠ 0 for all t, so Q ≫ 0 along the orbit by the positivity lemma, which forces P ≡ p\*. But then 0 = P' = −k₂∘p\*∘Q ≪ 0, a contradiction. So q → 0, and p → p\* as in Step 3.

Step 5 (λ\_H > 0). Let X = R₊ⁿ × R₊ⁿ (closed, convex), X₀ = {q ≠ 0} (relatively open, convex, forward invariant by the positivity lemma) and ∂X₀ = {q = 0} (invariant). The time-t maps are compact and point dissipative (Step 2). Write E₀ = (p\*, 0). On ∂X₀ every solution tends to E₀. Moreover, a full orbit in ∂X₀ that is bounded in backward time has P(t) − p\* = e^{−(t−s)B}(P(s) − p\*) for all s < t, so P ≡ p\* (as in the next item). Hence {E₀} is the largest compact invariant set in ∂X₀, there is no homoclinic orbit in ∂X₀, and {E₀} is acyclic. Fix δ < λ\_H/K.

- {E₀} is isolated in X. Let (P, Q) be a full orbit staying within δ of E₀. If Q(s) ≠ 0 for some s, then for t ≥ s, k₂∘P∘Q ≥ k₂∘(p\* − δ1)∘Q gives Q' ≥ (A\_H − δ diag k₂)Q, so φᵀQ grows like e^{(λ\_H − δK)(t − s)}, leaving the δ-neighbourhood. So Q ≡ 0, and then P(t) − p\* = e^{−(t−s)B}(P(s) − p\*) has norm ≤ e^{−μ(t−s)}δ for every s < t; letting s → −∞ gives P ≡ p\*.
- No solution starting in X₀ tends to E₀. If one stayed within δ of E₀ for t ≥ T, the same inequality would make φᵀq grow exponentially from φᵀq(T) > 0.

The acyclicity theorem for semiflows (Hale and Waltman 1989, Theorem 4.1) then gives uniform persistence: lim inf |q(t)| ≥ η₁ > 0 for all solutions in X₀. By Magal and Zhao (2005), X₀ has a compact global attractor A₀, which contains an equilibrium. Every point of A₀ lies on a full orbit in X₀, so q ≫ 0 on A₀, and by compactness min\_i q\_i ≥ η > 0 on A₀. The omega-limit set of every solution starting in X₀ lies in A₀, so lim inf min\_i q\_i(t) ≥ η. The equilibrium has q ≫ 0, and p ≫ 0 because p = (ρ\_pL + diag(k₁ + k₂∘q))⁻¹k₀. ∎

**How small can the persistent load be?** At a toxic equilibrium, ρΣ\_k w\_jk q\_k = (ρd\_j + k₃,ⱼ − k₂,ⱼp\_j)q\_j, so q\_j ≥ ρΣ\_k w\_jk q\_k/(ρd\_j + k₃,ⱼ) > 0. In a region that is subcritical on its own (k₃,ⱼ > k₂,ⱼp\_j), q\_j ≤ ρΣ\_k w\_jk q\_k/(k₃,ⱼ − k₂,ⱼp\_j). So a subcritical region joined to the active core only through weak, slow links carries a load proportional to those link weights, which can be negligibly small even though it is positive.

### Theorem I.3: how much drug stops spread

Model a drug as extra clearance δ\_i ≥ 0 in region i: r becomes r − δ in model K, and k₃ becomes k₃ + δ in model H. In both models the threshold matrix becomes A − diag(δ) (with A = A\_H for model H). By Theorems I.1 and I.2 the drug stops spread for every seed iff Λ(δ) := λ\_max(A − diag δ) ≤ 0. Assume λ₀ > 0, so the disease spreads without drug.

**(a) Uniform dose.** Λ(δ1) = λ₀ − δ, so the smallest uniform dose that stops spread is exactly λ₀. In model K a smaller uniform dose lowers the final load but never stops spread (Theorem I.5). For model H a uniform dose below λ\_H never stops spread (Theorem I.2(2)), for any ρ\_p. When ρ\_p = 0, eliminating p\_i = k₀,ᵢ/(k₁,ᵢ + k₂,ᵢq\_i) at equilibrium shows that the toxic equilibria are the positive equilibria of the cooperative system q' = −ρLq + q∘(k₀∘k₂/(k₁ + k₂∘q) − k₃ − δ1), whose per-capita growth decreases strictly in q\_i; the monotonicity argument of Theorem I.5 applies with b∘(u + v) replaced by the difference quotient of q∘g(q), g\_i(q\_i) = k₀,ᵢk₂,ᵢ/(k₁,ᵢ + k₂,ᵢq\_i), and with Theorem I.1(3), whose proof uses only that the per-capita growth is strictly decreasing and negative for large loads, so the load decreases strictly in every region as δ increases. With ρ\_p > 0 this is open.

**(b) Shape of the set of stopping doses.** Λ is convex, nonincreasing in each δ\_i, and changes by at most max\_i |δ\_i − δ'\_i| between doses δ and δ'. The stopping doses are exactly the δ ≥ 0 with diag(δ) − A positive semidefinite, a closed convex set, so finding the smallest total dose is a semidefinite programme. Every stopping dose satisfies Σ\_i φ\_i²δ\_i ≥ λ₀. Any X ⪰ 0 with X\_ii ≤ 1 gives the lower bound Σ\_i δ\_i ≥ tr(AX) on the total dose; X = φφᵀ/max\_i φ\_i² gives Σ\_i δ\_i ≥ λ₀/max\_i φ\_i². These facts are the network-epidemic resource-allocation results of Preciado et al. (2013, 2014) transferred to this setting.

**(c) Clearance confined to chosen regions (new).** Let S be a nonempty proper set of regions, N the rest, and give dose δ̄ ≥ 0 on S only. Write A\_SS, A\_SN = ρW\_SN and A\_NN for the blocks of A, and μ\_N = λ\_max(A\_NN).

1. If μ\_N ≥ 0, no dose on S stops spread: Λ(δ̄1\_S) > μ\_N ≥ 0 for every δ̄. This also holds for any dose supported on S, uniform or not.
2. If μ\_N < 0, the matrix A\_NN is invertible with (−A\_NN)⁻¹ ≥ 0, the dose δ̄ stops spread iff δ̄ ≥ δ̄\*(S), and


$$\bar\delta^*(S) = \lambda_{\max}\!\left(A_{SS} + \rho^2\, W_{SN}\,(-A_{NN})^{-1}\,W_{NS}\right) > 0 .$$


3. Under the same assumption μ\_N < 0,


$$\frac{\lambda_0}{\sum_{i\in S}\varphi_i^2} \;\le\; \bar\delta^*(S) \;\le\; \lambda_{\max}(A_{SS}) + \frac{\rho^2\,\|W_{SN}\|^2}{|\mu_N|} ,$$


with ‖·‖ the spectral norm.
4. As δ̄ → ∞, Λ(δ̄1\_S) decreases to μ\_N, whatever the sign of μ\_N.
5. If μ\_N < 0, a dose δ supported on S stops spread iff diag(δ\_S) − M\_S is positive semidefinite, where M\_S = A\_SS + ρ²W\_SN(−A\_NN)⁻¹W\_NS.

In words: boosting clearance only in S works at best like turning S into a perfect sink. It can stop spread only if the rest of the brain, drained through S, is subcritical. When it is, the dose needed is the top eigenvalue of an effective matrix on S in which the treated regions' net growth and their mutual coupling are both increased by protein fed back through the untreated network (the Schur-complement operation known as Kron reduction, Dörfler and Bullo 2013, applied to A). For a single treated region k, when μ\_N < 0 for N the set of all regions other than k,


$$\bar\delta^*(\{k\}) = r_k - \rho d_k + \rho^2\, w_k^{\mathsf T}(-A_{NN})^{-1} w_k , \qquad w_k = (w_{kj})_{j\ne k} .$$


**Proof.** (b) Λ(δ) = max over unit x of xᵀAx − Σ\_i δ\_i x\_i², a maximum of affine functions that are nonincreasing in each δ\_i, so Λ is convex and nonincreasing; for unit x, |Σ\_i(δ\_i − δ'\_i)x\_i²| ≤ max\_i |δ\_i − δ'\_i|. Λ ≤ 0 iff A − diag δ is negative semidefinite. Taking x = φ gives Λ(δ) ≥ λ₀ − Σ\_i φ\_i²δ\_i. For X ⪰ 0 with X\_ii ≤ 1 and diag δ − A ⪰ 0, 0 ≤ tr((diag δ − A)X) ≤ Σ\_i δ\_i − tr(AX).

(c) Write x = (y, z) with y on S and z on N, and A\_δ̄ = A − δ̄ diag(1\_S).

Item 1. Taking y = 0 gives Λ(δ̄1\_S) ≥ μ\_N. For strictness, let C be a connected component of the graph on N with λ\_max(A\_CC) = μ\_N (A\_NN is block diagonal over components), and let z be the top eigenvector of A\_CC, positive on C and zero elsewhere in N. Edges from C go only to C or S, and the whole graph is connected, so C has an edge to S and v = W\_SC z is a nonzero vector ≥ 0. With y = εv, xᵀA\_δ̄x − μ\_N|x|² = 2ερ|v|² + ε²(vᵀ(A\_SS − δ̄I)v − μ\_N|v|²) > 0 for small ε > 0. The same computation works with any diagonal dose on S in place of δ̄I.

Item 2. If A\_NN is negative definite, the symmetric block matrix A\_δ̄ is negative semidefinite iff its Schur complement A\_SS − δ̄I − A\_SN A\_NN⁻¹ A\_NS = M\_S − δ̄I is. So δ̄ stops spread iff δ̄ ≥ λ\_max(M\_S). Since λ₀ > 0, A itself is not negative semidefinite, so M\_S is not either, and λ\_max(M\_S) > 0. Item 5 is the same argument with diag(δ\_S) in place of δ̄I. (−A\_NN)⁻¹ ≥ 0 because −A\_NN is a nonsingular M-matrix.

Item 3. The lower bound is (b) with δ = δ̄1\_S. For the upper bound, with a\_S = λ\_max(A\_SS) and b\_S = ρ‖W\_SN‖, xᵀA\_δ̄x ≤ (a\_S − δ̄)|y|² + 2b\_S|y||z| + μ\_N|z|². This is ≤ 0 for all x when the 2×2 matrix with rows (a\_S − δ̄, b\_S) and (b\_S, μ\_N) is negative semidefinite, which holds when δ̄ ≥ a\_S + b\_S²/|μ\_N| (its determinant is then ≥ 0 and its trace < 0).

Item 4. Fix ε > 0 and the level ℓ = μ\_N + ε, so ℓI − A\_NN is positive definite. A\_δ̄ − ℓI is negative semidefinite iff A\_SS − (δ̄ + ℓ)I + A\_SN(ℓI − A\_NN)⁻¹A\_NS is, which holds for all large δ̄. So Λ(δ̄1\_S) ≤ μ\_N + ε for large δ̄, and with item 1 and monotonicity, Λ(δ̄1\_S) decreases to μ\_N. ∎

### Theorem I.4: transport rate and uneven clearance

Fix r and let λ₀(ρ) = λ\_max(−ρL + diag r). Let r̄ be the mean of r, σ² = (1/n)Σ\_i(r\_i − r̄)², r\_max = max\_i r\_i, and, when σ > 0, v = (r − r̄1)/|r − r̄1|. L⁺ is the pseudoinverse of L.

1. λ₀(ρ) is convex and nonincreasing in ρ, λ₀(0) = r\_max, and λ₀(ρ) → r̄ as ρ → ∞.
2. λ₀(ρ) ≥ r̄ for every ρ, with equality iff r is constant (then λ₀ ≡ r̄). If r is not constant, λ₀ is strictly decreasing.
3. If σ > 0, then for every ρ ≥ 0


$$\frac{\sqrt{h^2+4\sigma^2}-h}{2} \;\le\; \lambda_0(\rho)-\bar r \;\le\; \frac{\sqrt{g^2+4\sigma^2}-g}{2},$$

$$h=\bar r - v^{\mathsf T}\mathrm{diag}(r)\,v+\rho\, v^{\mathsf T}Lv,\qquad g=\rho\mu_2-(r_{\max}-\bar r).$$


4. As ρ → ∞,


$$\lambda_0(\rho) = \bar r + \frac{1}{n\rho}\,(r-\bar r\mathbf 1)^{\mathsf T} L^{+}(r-\bar r\mathbf 1) + O(\rho^{-2}), \qquad (r-\bar r\mathbf 1)^{\mathsf T} L^{+}(r-\bar r\mathbf 1) = -\tfrac12\sum_{i,j}(r_i-\bar r)(r_j-\bar r)\,R_{ij},$$


where R\_ij is the effective resistance between regions i and j.

**What this means.**

- **Uneven clearance costs.** The theorem is about unevenness of r = conversion − clearance. If conversion a is the same in every region, then at a fixed mean clearance any unevenness of clearance raises λ₀ above its even-clearance value r̄, so the uniform dose needed rises from max(r̄, 0) to max(λ₀, 0). If conversion varies, clearance that tracks conversion is protective. For example, two linked regions (w = 1, ρ = 1) with a = (2, 0) give λ₀ = 0.41 under even clearance (1, 1) but λ₀ = 0 under matched clearance (2, 0).
- **Where the unevenness sits matters.** By item 4, the first-order cost is (1/(nρ))Σ\_{k≥2}(u\_kᵀ(r − r̄1))²/ℓ\_k, with ℓ\_k, u\_k the nonzero eigenvalues and eigenvectors of L. Deviations that follow slowly varying network modes (small ℓ\_k) cost most; deviations that alternate between neighbouring regions cost least. In resistance form, pairs with opposite deviations add to the cost in proportion to their effective resistance, and pairs with deviations of the same sign subtract from it. So a poorly cleared territory at the periphery of the network, such as one weakly connected module, costs more than the same values interleaved finely with well-cleared regions. Contiguity alone does not decide this: on a path of 20 regions with four poorly cleared ones (r = 1 against r = −1), a contiguous block in the middle has first-order coefficient 3.5, while four alternate regions at one end have 8.9. This ordering is asymptotic in ρ and can reverse at moderate ρ. Items 3 and 4 give the cost explicitly; it is of order σ² over ρ times network connectivity once ρμ₂ is large compared with r\_max − r̄.
- **Faster transport protects when clearance wins on average.** If r̄ < 0 < r\_max, there is exactly one critical transport rate ρ\_c in (0, ∞), and spread occurs iff ρ < ρ\_c.
- **For model H** the same statements hold with r = k₂∘p\* − k₃ when p\* is held fixed. If the healthy protein moves at the same rate (ρ\_p = ρ), p\* changes with ρ and the protective effect can reverse. Example: two regions with k₀ = (10, 0.01), k₁ = k₃ = (1, 1), k₂ = (0.01, 1) give λ\_H = −0.90 at ρ = 0, −0.24 at 0.1, +1.11 at 0.5 and +1.84 at 2, because transport carries healthy substrate into the vulnerable region.

**Proof.** (1) λ₀(ρ) = max over unit x of xᵀdiag(r)x − ρxᵀLx, a maximum of affine nonincreasing functions of ρ (xᵀLx ≥ 0). λ₀(0) = r\_max. The limit follows from item 3 (if σ = 0, λ₀ ≡ r̄).

(2) x = 1/√n gives λ₀ ≥ r̄, with equality iff 1 is a top eigenvector, which (since L1 = 0) happens iff r is constant. If r is not constant, λ₀ > r̄ everywhere. A convex nonincreasing function that is constant on an interval [ρ₁, ρ₂] with ρ₁ < ρ₂ is constant on [ρ₁, ∞), so it would equal its limit r̄ there, a contradiction.

(3) Upper bound: write a unit x as αu + y with u = 1/√n, y ⊥ u, α² + |y|² = 1. With Γ = diag(r), xᵀΓx = α²r̄ + 2αuᵀ(Γ − r̄I)y + yᵀΓy, and |uᵀ(Γ − r̄I)y| ≤ |(Γ − r̄I)u||y| = σ|y|. Also yᵀ(Γ − ρL)y ≤ (r\_max − ρμ₂)|y|². So xᵀAx is at most the quadratic form of the 2×2 matrix with rows (r̄, σ) and (σ, r\_max − ρμ₂) at (|α|, |y|), and λ₀ is at most that matrix's top eigenvalue. Lower bound: take x = (u + tv)/√(1 + t²). Since uᵀΓv = σ, uᵀv = 0 and vᵀLu = 0, xᵀAx = (r̄ + 2tσ + t²(vᵀΓv − ρvᵀLv))/(1 + t²). Its maximum over t is the top eigenvalue of the matrix with rows (r̄, σ) and (σ, vᵀΓv − ρvᵀLv).

(4) Put ε = 1/ρ, so λ₀(ρ) = ρμ(ε) with μ(ε) = λ\_max(−L + εΓ). At ε = 0 the top eigenvalue 0 of −L is simple with eigenvector u, so μ is analytic near 0 (Kato 1995), with μ(ε) = εuᵀΓu + ε²Σ\_{k≥2}(u\_kᵀΓu)²/ℓ\_k + O(ε³), where ℓ\_k, u\_k are the nonzero eigenvalues and eigenvectors of L. The sum equals ((Γ − r̄I)u)ᵀL⁺((Γ − r̄I)u) = (1/n)(r − r̄1)ᵀL⁺(r − r̄1). The resistance form follows from R\_ij = (e\_i − e\_j)ᵀL⁺(e\_i − e\_j) and Σ\_i(r\_i − r̄) = 0. Consequence: λ₀ is continuous and strictly decreasing from r\_max > 0 to r̄ < 0, so ρ\_c is unique. ∎

Items 1 and 2 extend to this setting the patch-model results of Allen, Bolker, Lou and Nevai (2007), Gao (2019) and Gao and Dong (2020) on the reproduction number. The expansion in item 4 is standard second-order perturbation theory; a related 1/(movement rate) correction through a group inverse of the Laplacian is in Tien, Shuai, Eisenberg and van den Driessche (2015).

### Theorem I.5: slowing versus stopping

In model K with uniform dose δ in [0, λ₀), let q\*(δ) ≫ 0 be the toxic equilibrium. Then q\*(δ) is strictly decreasing in δ in every region, q\*(δ) → 0 as δ → λ₀, and


$$q^*(\delta) = \frac{\lambda_0-\delta}{\sum_i b_i\varphi_i^3}\,\varphi + O((\lambda_0-\delta)^2).$$


So a dose below threshold still lets every seed grow to a nonzero load, which vanishes only linearly as the dose approaches λ₀. Near threshold the load takes the shape of the top eigenvector φ, so the regions with the largest φ\_i carry most of it. The proof shows that the part of q\*(δ) orthogonal to φ satisfies |z| ≤ 2 max\_i b\_i |q\*(δ)|²/(λ₀ − λ₁) whenever λ₀ − δ ≤ (λ₀ − λ₁)/2, where λ₁ is the second-largest eigenvalue of A, so the eigenvector shape of the load is guaranteed only when |q\*(δ)| is small compared with (λ₀ − λ₁)/max\_i b\_i, which holds as λ₀ − δ → 0. The full error is O((λ₀ − δ)²) as δ → λ₀; a uniform bound on the whole range λ₀ − δ ≤ (λ₀ − λ₁)/2 is not proved here (in tests on 400 random networks the error stayed below 2.1·max\_i b\_i(λ₀ − δ)²/((λ₀ − λ₁)(Σ\_i b\_iφ\_i³)²) on that range). The true error can be much smaller (it vanishes for two identical coupled regions). In a weakly coupled, slightly asymmetric two-region network (r = (1, 0.999), ρ = 0.001, b = 1, gap 0.0022) the error relative to the leading term was 25% at λ₀ − δ = 0.1, far outside that range, and 0.9% at 0.0001. This is an instance of bifurcation from a simple eigenvalue (Crandall and Rabinowitz 1971), with the standard leading coefficient.

**Proof.** Monotonicity: for δ < δ', u = q\*(δ) and v = q\*(δ') satisfy (A − δI)v − b∘v² = (δ' − δ)v ≫ 0, so v is a strict subsolution of the δ-system, and the solution from v increases to u (Theorem I.1), so v ≤ u. Subtracting the two equilibrium equations, (A − δI − diag(b∘(u + v)))(u − v) = −(δ' − δ)v. The matrix on the left is irreducible Metzler with top eigenvalue below that of A − δI − diag(b∘u), which is 0, so its negative is a nonsingular irreducible M-matrix with an inverse whose entries are all positive. Hence u − v ≫ 0.

Limit: q\*(δ) decreases to some q̂ ≥ 0 as δ → λ₀, and q̂ is an equilibrium of the system with δ = λ₀, which has no nonzero equilibrium by Theorem I.1(2). So q̂ = 0.

Expansion: write q\* = sφ + z with s = φᵀq\* > 0 and z ⊥ φ, and let ε = λ₀ − δ. Multiplying the equilibrium equation by φᵀ gives εs = Σ\_i b\_iφ\_i(q\*\_i)². Projecting onto the orthogonal complement of φ gives (A − δI)z = P(b∘q\*²) with P = I − φφᵀ. There A − δI has eigenvalues ≤ λ₁ − δ, so for ε ≤ (λ₀ − λ₁)/2, |z| ≤ 2 max\_i b\_i |q\*|²/(λ₀ − λ₁). As q\* → 0, z = O(|q\*|²) and s = |q\*|(1 + o(1)), so εs = s²Σ\_i b\_iφ\_i³ + O(s³). Hence s = ε/Σ\_i b\_iφ\_i³ + O(ε²) and z = O(ε²) as ε → 0. ∎

### Numerical checks

Python (numpy, scipy) on random connected, modular, lognormally weighted graphs of 10 to 83 regions, used as stand-ins for a parcellated connectome, with random signed r, ρ and b (scripts check.py and fo.py, seed 1; in the repository given in Section 5.3).

- **Theorem I.3.** On the 12 of 40 random graphs where the targeted dose is feasible, the exact dose gave Λ(δ̄\*(S)1\_S) = 0 to within 10⁻⁸, was minimal, and satisfied both bounds. On the other 28, a dose of 10⁸ left Λ > 0, and Λ(δ̄1\_S) stayed above μ\_N at δ̄ = 10³ (larger δ̄ is below floating-point resolution). An independent rerun with a separately written script on 600 further random graphs (274 feasible and 137 infeasible targeted cases) agreed, including non-uniform doses and the single-region formula (script rand13.py).
- **Theorem I.4.** The two-sided bound held on every case (600 graph and ρ pairs in an independent rerun, and 20,000 in a second one). The first-order term matched: (λ₀ − r̄)ρ approached (1/n)(r − r̄1)ᵀL⁺(r − r̄1) as ρ grew from 10 to 1,000, on five graphs.
- **Theorems I.1 and I.5.** Direct ODE integration gave extinction below threshold, and convergence to the same equilibrium from different seeds above it. The near-threshold formula had relative error proportional to λ₀ − δ, as predicted.
- **Theorem I.2.** Heterodimer runs with region-dependent k₀ to k₃ and ρ\_p > 0 at λ\_H = −0.3, 0 and +0.3 showed exponential extinction, slow algebraic extinction, and convergence to a toxic equilibrium, respectively. In all 25 supercritical runs, Newton's method from the final state found an equilibrium with residual below 4 × 10⁻¹⁵, q ≫ 0, and all Jacobian eigenvalues in the left half-plane. In one run the smallest regional load was 3 × 10⁻⁸: a region joined to the active core only by a weak link, as described after Theorem I.2. An independent search of about 6,000 supercritical networks with 2 to 6 regions found no case with two toxic equilibria or an unstable one; that is numerical evidence only.

Section 4 evaluates the feasibility condition and the targeted dose of Theorem I.3 on a public group connectome.

### What is new and what is not

**Known:** the threshold principle itself (top eigenvalue of the linearised operator) for cooperative sublinear systems (Smith 1995; Zhao 2017) and SIS patch models (Allen et al. 2007); the full global threshold for model H, as an epidemic patch model (Wang and Zhao 2004; Li and Shuai 2009); convexity and semidefinite formulations of minimal-cost control of the top eigenvalue (Preciado et al. 2013, 2014); monotonicity and convexity in transport (Allen et al. 2007; Gao 2019; Gao and Dong 2020) and a first-order expansion in 1/(movement rate) (Tien et al. 2015); the bifurcation behind Theorem I.5. In the neurodegeneration literature, critical clearance has been derived by linear stability analysis with uniform clearance (Thompson et al. 2020; Alexandersen et al. 2024), in aggregation network models with treatment, including targeted clearance of particular aggregate sizes (not of brain regions) (Brennan and Goriely 2025), and studied with spatially varying clearance by simulation (Brennan et al. 2023).

**New here, as far as we found:**

1. The exact minimal dose δ̄\*(S) for clearance confined to a set of regions, the test that it can work at all (the drained remainder must be subcritical), and its two-sided bounds (Theorem I.3(c)). The tools are elementary: a Schur complement and the limit of a large potential on a subset (compare the refuge and Dirichlet-limit arguments in Cantrell and Cosner 2003).
2. The explicit two-sided bounds on the cost of uneven net growth (Theorem I.4, item 3), and the first-order term written as a resistance-weighted variance (item 4; the expansion itself is standard, compare Tien et al. 2015).
3. Bringing Li and Shuai's threshold theorem to protein-spread models, which gives the global critical clearance with region-dependent rates and transported healthy protein, where the threshold depends on the nonuniform healthy profile p\*.

**Caveats.** Transport is symmetric; clearance is linear; the model is a deterministic ODE on a fixed graph; regional rates for TDP-43 in humans have not been measured, so the results are structural rather than quantitative predictions.

### Open problems and formalisation

- **Uniqueness above threshold in model H with ρ\_p > 0.** Is the toxic equilibrium unique and globally stable when the healthy protein is transported? Li and Shuai settle ρ\_p = 0 and a proportionality case; numerical searches found no counterexample.
- **Directed transport.** Theorems I.3 and I.4 use symmetry (variational formulas). With directed transport, the dose in Theorem I.3(c) should be replaced by a Perron-root condition on the Schur complement, which needs a separate proof.
- **Formalisation in Lean.** Not yet done for Part I. The linear-algebra core (Theorem I.3(b) and (c), Theorem I.4(3)) is the natural first target. The dynamical parts depend on Perron-Frobenius, comparison theorems and persistence theory, which are not in Mathlib in usable form.



## 3. Part II: recovering where spread started

In the linear network-diffusion model, one noiseless whole-brain snapshot determines the seed region uniquely, with no knowledge of the elapsed time, spreading rate, clearance rate or amount of protein; two snapshots a known time apart also give the onset time. Noise is the real obstacle. With the age known, the largest noise a protein snapshot can tolerate, which we bound above and below with matching rates, shrinks like exp(−θμ₂) for a seed whose Fiedler value is shared by no other region, where θ is the diffusion age and μ₂ the network's (simple) Fiedler eigenvalue. When the onset time is unknown, which side of the Fiedler cut the seed lies on stays recoverable at that rate, but telling apart two candidate seeds on the same side gets harder at least like exp(−θμ₃) (exactly that rate under the condition R ≠ 0 of Theorem II.4(b2)), and extra scans do not repair this. With elapsed time and rate known, a cumulative atrophy map keeps the seed: its absolute noise threshold stays bounded below for all large times, and relative to the map's size it shrinks only like 1/T. With known parameters, the uniqueness result extends to Fisher–KPP and other models with a local reaction term.

### 3.1 Results at a glance

| Question | Answer | Where |
| --- | --- | --- |
| Does one whole-brain snapshot fix the seed? | Yes, for every observation c·h(L)e\_s with h > 0 on the spectrum: unknown time, rate, clearance and amount, concentration or atrophy | Theorem II.1 |
| What fixes the onset time? | Two snapshots a known time apart; one snapshot never does when the rate is unknown | Theorem II.2 |
| How much noise can one snapshot take (age known)? | Threshold c‖K\_θe\_s‖·sin(ω/2), ω the angle to the nearest rival, sharp against that rival; decays like exp(−θμ₂) when the seed's Fiedler value is shared by no other region | Theorem II.3 |
| What does an unknown onset time cost (μ₂ simple)? | No loss of rate for seeds on opposite sides of the Fiedler cut (rate μ₂, smaller constant); for seeds on the same side or on the cut, decay at least like exp(−θμ₃), exactly that rate for same-side pairs under the condition R ≠ 0 of Theorem II.4(b2) | Theorem II.4 |
| Mirror-symmetric network: seed versus its mirror image? | Distinguishable at rate μ\_a (slowest antisymmetric mode at the seed), whatever the onset time and amount | Theorem II.5 |
| Do more scans help? | With scan spacing h fixed, the threshold rises by a bounded factor however many scans (stacked distance at most d\_θ·(1 − e^{−2hμ₂})^{−1/2}); the unknown-onset rate μ₃ persists | Theorem II.6 |
| Atrophy instead of protein (time and rate known)? | Absolute threshold bounded below for T ≥ 1/(βμ\_r); relative threshold of order 1/T, not exponential | Theorem II.7 |
| Only some regions measured (known ages)? | Seed recoverable iff no difference e\_s − e\_s′ is unobservable; then two snapshots at generic known ages suffice; one measurement and one snapshot never suffice | Theorem II.8 |
| Fisher–KPP (known parameters)? | One snapshot fixes seed, amount and elapsed time; low-amplitude data obey the linear noise bounds up to an explicit error | Theorem II.9, Proposition II.10 |

### 3.2 Model and notation

The brain network is a connected weighted undirected graph on n ≥ 2 regions with weights w\_ij = w\_ji ≥ 0. Its combinatorial Laplacian is L = D − W, with D the diagonal matrix of weighted degrees. L is symmetric positive semidefinite, and connectedness makes its kernel the span of the all-ones vector 1.

Write the distinct eigenvalues of L as 0 = μ₁ < μ₂ < … < μ\_r (Fiedler 1973 called μ₂ the algebraic connectivity) and the orthogonal projector onto the μ\_k-eigenspace as P\_k, so L = Σ\_k μ\_kP\_k and P₁ = (1/n)11ᵀ. When μ₂ is simple, φ₂ is a unit eigenvector (the Fiedler vector) and P₂ = φ₂φ₂ᵀ. For a function h on the spectrum, h(L) = Σ\_k h(μ\_k)P\_k. The heat kernel is K\_θ = e^{−θL} = Σ\_k e^{−θμ\_k}P\_k. Norms are Euclidean and e\_s is the s-th standard basis vector.

The spreading model is network diffusion in the style of Raj, Kuceyeski and Weiner (2012): x′ = −βLx, x(0) = c·e\_s, with seed region s, seeded amount c > 0 and rate β > 0. A snapshot taken a time T after seeding is x(T) = cK\_θe\_s with diffusion age θ = βT. Raj et al. use a degree-normalized Laplacian. Theorem II.1 covers that operator too; Sections 3.4–3.7 use the combinatorial Laplacian, and the normalized case is discussed in Section 3.11. Variants with clearance (x′ = −βLx − γx) and cumulative atrophy are treated where stated.

Three standard facts are used throughout.

- (F1) K\_θ has strictly positive entries for θ > 0: K\_θ = e^{−θd}e^{θ(dI − L)} with d the largest degree, and dI − L is entrywise nonnegative and irreducible.
- (F2) 1ᵀK\_θ = 1ᵀ, so the total amount is conserved, and P₁K\_θ = P₁.
- (F3) For s ≠ s′, P₁(e\_s − e\_s′) = 0 and Σ\_{k≥2}‖P\_k(e\_s − e\_s′)‖² = ‖e\_s − e\_s′‖² = 2.

A decoder is any map from data to a region. Noise η is arbitrary with ‖η‖ ≤ ε (worst case, Euclidean norm).

### 3.3 Uniqueness from one whole-brain snapshot

**Lemma II.1.1.** Let H be a symmetric positive definite matrix and i ≠ j. Then He\_j is not a scalar multiple of e\_i.

*Proof.* The j-th entry of He\_j is e\_jᵀHe\_j > 0, while every multiple of e\_i has j-th entry 0. ∎

**Theorem II.1 (filter-blind identifiability).** Let L be any real symmetric matrix and let h, h′ be functions on its spectrum with h > 0 and h′ > 0 there. If c·h(L)e\_s = c′·h′(L)e\_s′ with c, c′ ≠ 0, then s = s′.

*Proof.* h(L) is invertible and h(L)^{−1}h′(L) = (h′/h)(L) is symmetric with positive eigenvalues, hence positive definite. The hypothesis gives e\_s = (c′/c)(h′/h)(L)e\_s′, which contradicts Lemma II.1.1 if s ≠ s′. ∎

Unknown parameters only change the positive filter, and the theorem allows the two filters to differ, so no parameter needs to be known. Covered observation models include:

- protein concentration x(T) = cK\_{βT}e\_s, with h(μ) = e^{−βTμ};
- concentration with clearance, h(μ) = e^{−(βμ+γ)T};
- cumulative atrophy a(T) = ∫₀ᵀ x(t)dt, with h(μ) = ∫₀ᵀ e^{−(βμ+γ)t}dt;
- any positive combination of these, or an average over an unknown distribution of onset times;
- the same with the symmetric normalized Laplacian L\_sym = D^{−1/2}LD^{−1/2}, and with the random-walk Laplacian D^{−1}L, since h(D^{−1}L) = D^{−1/2}h(L\_sym)D^{1/2} reduces that case to L\_sym.

**Remark II.1.2 (positivity is needed; directed networks).** Positivity of the filter cannot be dropped. If L has simple spectrum and every eigenvector entry at s is nonzero, then for any data y the sign-indefinite filter h(μ\_k) = (φ\_kᵀy)/φ\_k(s) gives h(L)e\_s = y, so every snapshot would be consistent with seed s. This is where Theorem II.1 differs from blind graph-filter identification, which bounds the filter's degree instead (Segarra et al. 2017). For a directed or asymmetric transport model x′ = Mx with M Metzler (nonnegative off-diagonal), uniqueness with unknown age still holds: if ce^{θM}e\_s = c′e^{θ′M}e\_s′ with θ′ ≥ θ (otherwise swap the roles), then e\_s = (c′/c)e^{(θ′−θ)M}e\_s′, and e^{τM} = e^{−κτ}e^{τ(M+κI)} has positive diagonal for κ large, so s = s′ as in Lemma II.1.1.

**Corollary II.1.3 (seed, amount and age).** For the pure diffusion snapshot y = cK\_θe\_s, the triple (s, c, θ) is determined by y.

*Proof.* s is unique by Theorem II.1. By (F2), c = 1ᵀy. Since n ≥ 2, e\_s is not a multiple of 1, so P\_ke\_s ≠ 0 for some k ≥ 2, and ‖P\_ky‖ = ce^{−θμ\_k}‖P\_ke\_s‖ is strictly decreasing in θ. ∎

**Theorem II.2 (onset time needs two scans).** (a) For x′ = −βLx with β, T > 0 unknown, one snapshot never determines β or T: (β, T) and (λβ, T/λ) give the same snapshot for every λ > 0. (b) Snapshots y₁ = x(T) and y₂ = x(T + Δ) with known Δ > 0 determine s, c, β and T. (c) With clearance, x′ = −βLx − γx and γ ≥ 0 unknown, two such snapshots determine s, c, β, γ and T.

*Proof.* (a) x(T) depends on (β, T) only through βT. (b) Corollary II.1.3 applied to y₁ and y₂ gives s, c, θ₁ = βT and θ₂ = β(T + Δ), so β = (θ₂ − θ₁)/Δ and T = θ₁/β. (c) Now y\_j = ce^{−γt\_j}K\_{βt\_j}e\_s. The mass m\_j = 1ᵀy\_j = ce^{−γt\_j} and the normalized profile y\_j/m\_j = K\_{βt\_j}e\_s give θ\_j = βt\_j by Corollary II.1.3. Then β and T follow as in (b), γ = ln(m₁/m₂)/Δ and c = m₁e^{γT}. ∎

So, for exact data, one scan fixes the location and two fix the onset date. The rest of this part shows why that is not the practical answer.

### 3.4 Noise: how fast the seed is forgotten (age known)

Data: y = cK\_θe\_s + η with θ known, c > 0 unknown, ‖η‖ ≤ ε. Write u\_j = K\_θe\_j. For s ≠ s′ let ω(s,s′) ∈ (0, π/2) be the angle between u\_s and u\_s′ (positive entries, by F1, make it acute), and define

- d\_θ(s,s′) = ‖K\_θ(e\_s − e\_s′)‖, the distance between equal-amount snapshots;
- δ\_θ(s,s′) = min over λ ≥ 0 of ‖u\_s − λu\_s′‖ = ‖u\_s‖·sin ω(s,s′), the distance from u\_s to the ray of seed s′.

The ray decoder returns the j minimizing dist(y, {λu\_j : λ ≥ 0}). Since dist(y, ray\_j) = ‖y‖·sin∠(y, u\_j) when that angle is at most π/2 and ‖y‖ otherwise, this is the smallest-angle decoder.

**Theorem II.3 (pairwise-sharp noise threshold, known age).** Let S be any set of candidate seeds containing s, the ray decoder choose among S, and ω\_s = min over s′ ∈ S, s′ ≠ s, of ω(s,s′).

(a) Achievability. If ‖η‖ < c‖u\_s‖·sin(ω\_s/2), the ray decoder returns s. With S = {s, s′} this is the two-candidate level c‖u\_s‖·sin(ω(s,s′)/2).

(b) Converse. For each s′ ≠ s put c′ = c‖u\_s‖/‖u\_s′‖. There is a data vector y\* at distance exactly c‖u\_s‖·sin(ω(s,s′)/2) from both cu\_s and c′u\_s′. That value is the two-candidate level of (a) for both instances, and every decoder errs on y\* for one of them. For the nearest rival it equals the level in (a) for any candidate set.

(c) Comparison with distances. sin(ω/2) lies between (sin ω)/2 and (sin ω)/√2, so the threshold τ\_θ(s) = c‖u\_s‖sin(ω\_s/2) satisfies (c/2)·min δ\_θ ≤ τ\_θ(s) ≤ (c/√2)·min δ\_θ, and


$$\frac{d_\theta(s,s')}{\sqrt{1+(n-1)e^{-2\theta\mu_2}}}\;\le\;\delta_\theta(s,s')\;\le\; d_\theta(s,s').$$


(d) Spectral rate. Let k\* = k\*(s,s′) be the smallest k ≥ 2 with P\_k(e\_s − e\_s′) ≠ 0. Then


$$e^{-\theta\mu_{k^*}}\,\lVert P_{k^*}(e_s-e_{s'})\rVert\;\le\; d_\theta(s,s')\;\le\;\sqrt{2}\,e^{-\theta\mu_{k^*}}.$$


*Proof.* (a) Since ‖η‖ < c‖u\_s‖, ⟨y, u\_s⟩ = c‖u\_s‖² + ⟨η, u\_s⟩ > 0, so the angle ∠(y, u\_s) is acute, and sin∠(y, u\_s) = dist(cu\_s, span y)/‖cu\_s‖ ≤ ‖cu\_s − y‖/‖cu\_s‖ = ‖η‖/(c‖u\_s‖) < sin(ω\_s/2). So ∠(y, u\_s) < ω\_s/2. For s′ ∈ S, s′ ≠ s, the triangle inequality for angles gives ∠(y, u\_s′) ≥ ω(s,s′) − ∠(y, u\_s) > ω\_s/2 > ∠(y, u\_s). If ∠(y, u\_s′) ≤ π/2, its sine is larger, so dist(y, ray\_s′) > dist(y, ray\_s); otherwise dist(y, ray\_s′) = ‖y‖ > dist(y, ray\_s). Either way the decoder returns s.

(b) cu\_s and c′u\_s′ have the same norm m₀ = c‖u\_s‖ and meet at angle ω. With b the unit bisector of their directions, y\* = m₀·cos(ω/2)·b is at distance m₀·sin(ω/2) from both. The instance (s′, c′) has two-candidate level c′‖u\_s′‖sin(ω/2) = m₀·sin(ω/2), the same value.

(c) The half-angle inequality uses cos(ω/2) ∈ [1/√2, 1]. For the distance bounds, the upper one takes λ = 1. For the lower one, split u\_j = a + v\_j with a = P₁u\_j = (1/n)1 and v\_j ⊥ 1. For real λ put σ = c − λ, w = c(v\_s − v\_s′) and v = v\_s′; then ‖cu\_s − λu\_s′‖² = σ²/n + ‖w + σv‖². Minimizing over σ gives ‖w‖² − ⟨w,v⟩²/(1/n + ‖v‖²) ≥ ‖w‖²/(1 + n‖v‖²) by Cauchy–Schwarz. Here ‖w‖ = c·d\_θ(s,s′) because P₁(e\_s − e\_s′) = 0, and n‖v‖² = nΣ\_{k≥2}e^{−2θμ\_k}‖P\_ke\_s′‖² ≤ (n − 1)e^{−2θμ₂}. Restricting to λ ≥ 0 only increases the distance; divide by c.

(d) d\_θ² = Σ\_{k≥k\*}e^{−2θμ\_k}‖P\_k(e\_s − e\_s′)‖²: keep the k\* term for the lower bound, and bound every exponential by e^{−2θμ\_k\*} and use (F3) for the upper bound. ∎

**Reading.** The threshold is τ\_θ(s), the same to within a factor √2 as (c/2)·min d\_θ once θ is moderate. "Pairwise-sharp" means that part (b) matches the two-candidate level of part (a), and for the nearest rival it matches the many-candidate level too; with many seeds the thresholds of different seeds interact, so a single exact value per seed is not claimed. For a seed s (μ₂ simple) whose Fiedler value φ₂(s) differs from every other region's, every rival has k\* = 2 and the threshold decays at the Fiedler rate μ₂. Reconstructing the whole initial pattern instead means inverting K\_θ, whose inverse has norm e^{θμ\_r}. So locating a single seed is exponentially ill-posed, but at the slowest rate of the network rather than the fastest.

**Caveat on constants.** The prefactor for k\* = 2 is |φ₂(s) − φ₂(s′)|, which can be tiny. At most n/3 entries of a unit vector exceed √(3/n) in size, so at least 2n/3 entries lie in an interval of length 2√(3/n), and some pair is closer than about 3√3·n^{−3/2} ≈ 5n^{−3/2}; on random graphs the closest pair is typically much closer still. For such near-ties the μ₃ and later terms dominate until θ is large. For a given network the computable quantity τ\_θ(s), not the asymptotic rate, is the honest threshold.

### 3.5 Unknown onset time and amount

Now θ and c are both unknown. Let M\_j = {λK\_te\_j : λ > 0, t > 0}, the cone of all noiseless snapshots for seed j, and


$$D_\theta(s,s') \;=\; \inf_{\lambda>0,\;t>0}\;\lVert K_\theta e_s-\lambda K_t e_{s'}\rVert .$$


Let ψ(s,s′) = inf\_t ∠(u\_s, K\_te\_s′), so sin ψ(s,s′) = D\_θ(s,s′)/‖u\_s‖, and ψ\_s = min over s′ ∈ S, s′ ≠ s, of ψ(s,s′). Here ψ(s,s′) > 0: for each t > 0 the angle is positive by Theorem II.1, and as t → 0 and t → ∞ it tends to ∠(u\_s, e\_s′) > 0 and ∠(u\_s, 1) > 0 (u\_s has positive entries and is not constant), so its infimum is positive. The cone decoder returns the j minimizing dist(y, M\_j), equivalently the smallest angle from y to M\_j. Exactly as in Theorem II.3(a), it returns s whenever ‖η‖ < c‖u\_s‖·sin(ψ\_s/2): then ∠(y, u\_s) < ψ\_s/2, and every ray of M\_s′ makes angle at least ψ(s,s′) − ∠(y, u\_s) > ∠(y, u\_s) with y. Conversely, for every ψ′ > ψ(s,s′) the bisector construction of Theorem II.3(b) gives data within c‖u\_s‖sin(ψ′/2) of cu\_s and of an equal-norm snapshot of seed s′. So the two-sided threshold is governed by D\_θ, and only D\_θ needs estimating. Always D\_θ ≤ δ\_θ ≤ d\_θ. The same argument, restricted to the rivals on the other side of the Fiedler cut, shows that the side of the seed (μ₂ simple, φ₂(s) ≠ 0) is decided correctly by the nearest cone whenever ‖η‖ < c‖u\_s‖·sin(ψ\_opp/2), where ψ\_opp is the smallest ψ(s,s′) over opposite-side or zero-Fiedler-value rivals; Theorem II.4(a) bounds sin ψ\_opp below by |φ₂(s)|e^{−θμ₂}/‖u\_s‖.

**Theorem II.4 (Fiedler side versus same side).** Assume μ₂ is simple with unit eigenvector φ₂, and let s ≠ s′.

(a) Opposite sides. If φ₂(s) ≠ 0 and φ₂(s)φ₂(s′) ≤ 0, then for every θ > 0


$$\lvert\varphi_2(s)\rvert\,e^{-\theta\mu_2}\;\le\; D_\theta(s,s')\;\le\;(\sum_{k\ge2}e^{-2\theta\mu_k}\lVert P_ke_s\rVert^2)^{1/2}\;\le\;e^{-\theta\mu_2}.$$


The lower bound holds even with t allowed to be any real number.

(b) Same side. Suppose φ₂(s)φ₂(s′) > 0. Let μ₃ denote the next distinct eigenvalue after μ₂, P₃ its projector, ν = μ₃/μ₂ > 1, χ = φ₂(s)/φ₂(s′) > 0, and


$$R \;=\; P_3e_s-\chi^{\nu}P_3e_{s'} .$$


(b1) For every θ > max(0, (ln χ)/μ₂), D\_θ(s,s′) ≤ (1 + χ^ν)e^{−θμ₃}.

(b2) If R ≠ 0, then for every θ ≥ θ₀,


$$D_\theta(s,s')\;\ge\;\tfrac14\lVert R\rVert\,e^{-\theta\mu_3}, \qquad \theta_0=\frac{1}{\mu_3-\mu_2}\,\ln\max\{1,\;\tfrac{\sqrt n}{2}(1+\chi^\nu),\;\tfrac{1+\chi^\nu}{2\lvert\varphi_2(s)\rvert},\;\tfrac{L_\nu\chi^\nu}{2}(\sqrt n+\tfrac{1}{\lvert\varphi_2(s)\rvert})\},$$


with L\_ν = ν·3^ν.

(c) Seed on the cut. If φ₂(s) = 0, then D\_θ(s,s′) ≤ 2e^{−θμ₃} for every s′.

*Proof of (a).* The P₂-component of K\_θe\_s − λK\_te\_s′ is (A − B)φ₂ with A = e^{−θμ₂}φ₂(s) and B = λe^{−tμ₂}φ₂(s′). As A ≠ 0 and B is zero or of opposite sign, |A − B| ≥ |A| for all λ ≥ 0 and real t. For the upper bound take λ = 1 and let t → ∞: K\_te\_s′ → P₁e\_s′ = P₁e\_s, so the distance tends to ‖(I − P₁)K\_θe\_s‖, the middle expression, which is at most e^{−θμ₂}(1 − 1/n)^{1/2}. ∎

*Proof of (b1).* Take λ = 1 and t = θ − (ln χ)/μ₂ > 0, so e^{−tμ\_k} = χ^{μ\_k/μ₂}e^{−θμ\_k} for every k. The P₁ components agree, and the P₂ components agree because e^{−tμ₂}φ₂(s′) = e^{−θμ₂}φ₂(s). The rest is Σ\_{k≥3}(e^{−θμ\_k}P\_ke\_s − e^{−tμ\_k}P\_ke\_s′), with orthogonal pieces. For k ≥ 3, e^{−θμ\_k} ≤ e^{−θμ₃} and, since t > 0, e^{−tμ\_k} ≤ e^{−tμ₃} = χ^νe^{−θμ₃}. Hence the norm is at most e^{−θμ₃}‖(I − P₁ − P₂)e\_s‖ + χ^νe^{−θμ₃}‖(I − P₁ − P₂)e\_s′‖ ≤ (1 + χ^ν)e^{−θμ₃}. ∎

*Proof of (b2).* By scaling take c = 1. Fix θ ≥ θ₀, put q = ‖R‖/4, and suppose some λ > 0 and real t give ‖K\_θe\_s − λK\_te\_s′‖ < qe^{−θμ₃}. Note ‖R‖ ≤ 1 + χ^ν, so q ≤ (1 + χ^ν)/4.

Step 1 (amount). The P₁-component has norm |1 − λ|/√n, so |1 − λ| < √nqe^{−θμ₃} ≤ 1/2, using e^{−θμ₃} ≤ e^{−θ(μ₃−μ₂)} and the second entry of θ₀.

Step 2 (Fiedler mode). With A, B as in (a), |A − B| < qe^{−θμ₃}. Write B = A(1 + ξ₁); then |ξ₁| < qe^{−θ(μ₃−μ₂)}/|φ₂(s)| ≤ 1/2 by the third entry. So λe^{−tμ₂} = χe^{−θμ₂}(1 + ξ₁).

Step 3 (transfer to mode 3). Raising e^{−tμ₂} = χe^{−θμ₂}(1 + ξ₁)/λ to the power ν gives λe^{−tμ₃} = χ^νe^{−θμ₃}·f(λ, 1 + ξ₁) with f(x, y) = x^{1−ν}y^ν. On [1/2, 3/2]², |∂\_xf| ≤ (ν − 1)3^ν and |∂\_yf| ≤ ν3^{ν−1}, so ξ₂ := f − 1 satisfies |ξ₂| ≤ L\_ν(|1 − λ| + |ξ₁|).

Step 4 (mode 3). The P₃-component is e^{−θμ₃}(R − ξ₂χ^νP₃e\_s′), of norm at least e^{−θμ₃}(‖R‖ − |ξ₂|χ^ν). By Steps 1–2, |ξ₂|χ^ν ≤ L\_νχ^νq(√n + 1/|φ₂(s)|)e^{−θ(μ₃−μ₂)} ≤ ‖R‖/2 by the fourth entry. So the P₃-component alone has norm at least 2qe^{−θμ₃}, a contradiction. ∎

*Proof of (c).* Take λ = 1 and t = θμ₃/μ₂. The P₁ components cancel. Because P₂e\_s = 0, ‖(I − P₁)K\_θe\_s‖ = ‖(I − P₁ − P₂)K\_θe\_s‖ ≤ e^{−θμ₃}, and ‖(I − P₁)K\_te\_s′‖ ≤ e^{−tμ₂} = e^{−θμ₃}. ∎

**Reading.** With the age known, the threshold for a generic pair decays at rate μ₂ (Theorem II.3). With the age unknown, the elapsed time can absorb the Fiedler-mode difference between two same-side seeds, and the rate drops to μ₃. When in addition φ₂(s) ≠ φ₂(s′), R ≠ 0 and θ ≥ θ₀, the ratio D\_θ/δ\_θ tends to zero like e^{−θ(μ₃−μ₂)}. For seeds on opposite sides the rate μ₂ survives, but the constant drops from |φ₂(s) − φ₂(s′)| to |φ₂(s)|, which is small when s is near the cut. The lower and upper bounds in (a) agree to leading order as θ grows. R ≠ 0 is a hypothesis; it held in every random test. If R = 0 and a fourth distinct eigenvalue μ₄ exists, the shift argument of (b1) shows D\_θ decays at least as fast as e^{−θμ₄}; if there is no fourth eigenvalue, R = 0 would make the two snapshots coincide, contradicting Theorem II.1, so R ≠ 0. If μ₂ is repeated (for example on a cycle), the dichotomy disappears whenever P₂e\_s ≠ 0 and P₂e\_s and P₂e\_s′ are not positively parallel: the P₂-component of K\_θe\_s − λK\_te\_s′ is e^{−θμ₂}P₂e\_s − λe^{−tμ₂}P₂e\_s′, of norm at least e^{−θμ₂}·dist(P₂e\_s, ray of P₂e\_s′) > 0, so the rate stays μ₂.

**Theorem II.5 (a seed versus its mirror image).** Let Π be the permutation matrix of an involutive automorphism of the weighted graph (ΠLΠ = L, Π² = I) and s̄ = π(s) ≠ s. Put P\_k⁻ = P\_k(I − Π)/2, and let μ\_a be the smallest μ\_k with P\_k⁻e\_s ≠ 0. Then for every θ > 0


$$\lVert P_a^-e_s\rVert\,e^{-\theta\mu_a}\;\le\;D_\theta(s,\bar s)\;\le\;\delta_\theta(s,\bar s)\;\le\;d_\theta(s,\bar s)\;\le\;\sqrt2\,e^{-\theta\mu_a}.$$


*Proof.* Π commutes with each P\_k, so P\_k⁻ is an orthogonal projector and P\_a⁻Π = −P\_a⁻. Hence P\_a⁻(K\_θe\_s − λK\_te\_s̄) = (e^{−θμ\_a} + λe^{−tμ\_a})P\_a⁻e\_s, of norm at least e^{−θμ\_a}‖P\_a⁻e\_s‖ for λ ≥ 0. μ\_a exists because Σ\_kP\_k⁻e\_s = (e\_s − e\_s̄)/2 ≠ 0. Finally K\_θ(e\_s − Πe\_s) = 2Σ\_ke^{−θμ\_k}P\_k⁻e\_s with P\_k⁻e\_s = 0 for μ\_k < μ\_a, so its norm is at most 2e^{−θμ\_a}‖(e\_s − e\_s̄)/2‖ = √2e^{−θμ\_a}. ∎

The theorem compares a seed only with its own mirror image; deciding the hemisphere means beating every rival in the other half, which it does not cover. If φ₂ is antisymmetric under Π and its sign matches the anatomical hemispheres, Theorem II.4(a) gives the hemisphere at rate μ₂ instead. Real connectomes are only approximately symmetric. D\_θ is continuous in the weights for fixed θ, but μ\_a and P\_k⁻ are not defined once symmetry breaks, so the rate statement does not transfer automatically.

**Theorem II.6 (more scans).** Take J scans at ages θ + τ\_j with known offsets 0 = τ₁ < … < τ\_J and a common unknown amount, and measure total noise in the Euclidean norm of the stacked data. Let δ⁽ᴶ⁾ and D⁽ᴶ⁾ be the stacked analogues of δ\_θ and D\_θ (infimum jointly over λ and, for D⁽ᴶ⁾, the common unknown age).

(a) δ\_θ(s,s′) ≤ δ⁽ᴶ⁾(s,s′) ≤ d\_θ(s,s′)(Σ\_je^{−2τ\_jμ₂})^{1/2}. For equally spaced offsets τ\_j = (j − 1)h the factor is below (1 − e^{−2hμ₂})^{−1/2} for every J.

(b) In the same-side case of Theorem II.4(b) and for θ > max(0, (ln χ)/μ₂), D\_θ(s,s′) ≤ D⁽ᴶ⁾(s,s′) ≤ (1 + χ^ν)e^{−θμ₃}(Σ\_je^{−2τ\_jμ₃})^{1/2}.

*Proof.* Lower bounds: keep only the first block. (a) With λ = 1, block j is K\_{θ+τ\_j}(e\_s − e\_s′), of norm at most e^{−τ\_jμ₂}d\_θ since every mode involved has μ\_k ≥ μ₂. (b) Use the λ = 1 and t of Theorem II.4(b1) for all blocks; block j is then at most (1 + χ^ν)e^{−(θ+τ\_j)μ₃}. ∎

So with fixed spacing h, later scans raise the threshold by a bounded factor: at most √2·(1 + (n − 1)e^{−2θμ₂})^{1/2}·(1 − e^{−2hμ₂})^{−1/2}, combining (a) with Theorem II.3(c) (Theorem II.3(a)–(c) hold for the stacked data with the same proofs, since stacked snapshots have positive entries). Many scans packed into a short window can gain up to about √J, but in the stacked-norm model the noise budget per scan then shrinks by the same factor. Part (b) is the main point: the unknown-onset rate μ₃ persists with any number of scans, so the exact onset identification of Theorem II.2 is not stable at the precision needed to remove the penalty. If β is unknown too, the infimum runs over more, D⁽ᴶ⁾ can only be smaller, and (b) still holds.

### 3.6 Atrophy maps keep the seed (elapsed time known)

Raj et al. model atrophy as accumulated exposure. Without clearance and with β and T known, the atrophy map is a(T) = ∫₀ᵀx(t)dt = cG\_Te\_s, with G\_T = Σ\_kg\_kP\_k, g\_k = (1 − e^{−βμ\_kT})/(βμ\_k) for k ≥ 2 and g₁ = T. Since z ↦ (1 − e^{−z})/z is decreasing, T = g₁ > g₂ > … > g\_r > 0. Define d^a, δ^a, ω^a from G\_T as d\_θ, δ\_θ, ω were defined from K\_θ.

**Theorem II.7 (atrophy).** (a) Theorem II.3(a), (b) and the half-angle comparison in Theorem II.3(c) hold with K\_θ replaced by G\_T (the distance bounds are replaced by (b) below): the pairwise-sharp threshold is c‖G\_Te\_s‖sin(ω^a\_s/2), between (c/2)min δ^a and (c/√2)min δ^a. (b) For s ≠ s′ and T > 0,


$$\frac{\sqrt2\,g_r}{\sqrt{1+(n-1)\,g_2^2/T^2}}\;\le\;\delta^a(s,s')\;\le\;d^a(s,s')\;\le\;\sqrt2\,g_2\;\le\;\frac{\sqrt2}{\beta\mu_2}.$$


(c) For T ≥ 1/(βμ\_r), g\_r ≥ (1 − e^{−1})/(βμ\_r), so the threshold is at least (c/2)·√2(1 − e^{−1})/(βμ\_r)·(1 + (n − 1)/(βμ₂T)²)^{−1/2}, a lower bound that increases with T.

(d) As T → ∞, d^a(s,s′) → ‖L⁺(e\_s − e\_s′)‖/β, with L⁺ the pseudoinverse of L.

(e) Relative to the map's size, the threshold is of order 1/T: the threshold divided by the map size c‖G\_Te\_s‖ is at most √n·g₂/T ≤ √n/(βμ₂T), and, for T ≥ 1/(βμ\_r), at least the bound in (c) divided by c(T/√n + g₂).

*Proof.* (a) G\_T has positive entries (an integral of positive kernels), so the proofs of Theorem II.3(a), (b) and of the half-angle comparison apply verbatim. (b) d^a² = Σ\_{k≥2}g\_k²‖P\_k(e\_s − e\_s′)‖² lies between 2g\_r² and 2g₂² by (F3). For δ^a repeat Theorem II.3(c) with ‖P₁G\_Te\_j‖² = T²/n and ‖(I − P₁)G\_Te\_s′‖² ≤ g₂²(1 − 1/n). Finally g₂ ≤ 1/(βμ₂). (c) For βμ\_rT ≥ 1, 1 − e^{−βμ\_rT} ≥ 1 − e^{−1}; and g₂/T ≤ 1/(βμ₂T). (d) (I − P₁)G\_T = Σ\_{k≥2}g\_kP\_k → Σ\_{k≥2}P\_k/(βμ\_k) = L⁺/β. (e) ‖G\_Te\_s‖² = T²/n + Σ\_{k≥2}g\_k²‖P\_ke\_s‖² lies between T²/n and (T/√n + g₂)²; combine with the upper bound (c/√2)·√2g₂ and with (c). ∎

**Reading.** A protein snapshot forgets the seed exponentially because the profile flattens towards uniform. Cumulative atrophy remembers the early, still-localized phase: its seed signal stays between c√2·g\_r and c√2·g₂, which tend to c√2/(βμ\_r) and c√2/(βμ₂), while the whole map grows like cT. With elapsed time and rate known, the tolerable noise is bounded below in absolute terms and shrinks only like 1/T relative to the map.

This bears on frontotemporal lobar degeneration with TDP-43 pathology (FTLD-TDP). No TDP-43 PET tracer is validated yet. A first-in-human candidate, ACI-19626, gave its first in-vivo images in 2026 and is in a Phase 1 trial (AC Immune 2026), so in practice the observable is regional atrophy. Within the linear model, with elapsed time and rate known, cumulative atrophy is the better-conditioned observation for locating the seed when T is large. Three cautions. FDG-PET hypometabolism reflects current dysfunction and is not modelled by ∫x dt. Atrophy may be an imperfect proxy for pathology (Vogel et al. 2020 caution against using grey-matter loss as a stand-in for tau). Real atrophy saturates, which the linear model ignores. The unknown-time case is open; numerically the unknown-time distance stayed bounded, apparently approaching min over j ≠ s and λ ≥ 0 of ‖L⁺(e\_s − λe\_j)‖/β, which we state as a conjecture.

### 3.7 When only some regions are measured

Suppose the data are y\_j = C·x(T\_j) at known ages θ₁, …, θ\_K > 0, where C is an m×n measurement matrix with nonnegative entries and no zero row (a restriction to m regions, or averages over regions). The unobservable subspace is N = {x : CK\_tx = 0 for all t > 0} = {x : CP\_kx = 0 for all k}; the two descriptions agree because exponentials with distinct rates are linearly independent.

**Theorem II.8 (partial observation, unknown amount).**

(a) If e\_s − e\_s′ ∈ N, seeds s and s′ with equal amounts give identical data at every age and for any number of snapshots.

(b) Call C source-separating if e\_s − e\_s′ ∉ N for all s ≠ s′. Then (b1) J ≥ r snapshots at distinct ages determine s and c; (b2) two snapshots determine s and c for all age pairs in (0,∞)² outside a closed set of Lebesgue measure zero.

(c) With one measurement row (m = 1) and one snapshot, the seed is never determined when the amount is unknown (n ≥ 2).

(d) If an automorphism Π satisfies CΠ = C (every measured region on the symmetry axis, or each measurement averaging a region with its mirror image), then e\_s − e\_π(s) ∈ N, so mirror seeds are indistinguishable.

*Proof.* (a) CK\_θce\_s = CK\_θce\_s′ for all θ.

(b1) The data are Y\_j = Σ\_ke^{−θ\_jμ\_k}·c·CP\_ke\_s. For distinct θ₁ > … > θ\_r and μ₁ < … < μ\_r, the r×r matrix [e^{−θ\_jμ\_k}] is a generalized Vandermonde matrix [z\_j^{μ\_k}] with z\_j = e^{−θ\_j}, nonsingular by strict total positivity of e^{xy}. So the data give c·CP\_ke\_s for each k. From k = 1, c·CP₁e\_s = (c/n)C1 with C1 ≠ 0 gives c, and source-separation makes s ↦ (CP\_ke\_s)\_k injective. This is a special case of dynamical-sampling results (Aldroubi, Cabrelli, Molter and Tang).

(b2) Let w\_j = (CK\_θ₁e\_j, CK\_θ₂e\_j), a vector with positive entries by (F1) and the assumptions on C. Seeds s, s′ give the same data for some amounts iff w\_s and w\_s′ are positively proportional. Since e\_s − e\_s′ ∉ N, some row o and some k have (CP\_k(e\_s − e\_s′))\_o ≠ 0. Put f\_j(θ) = (CK\_θe\_j)\_o > 0 and Δ(θ₁, θ₂) = f\_s(θ₁)f\_s′(θ₂) − f\_s(θ₂)f\_s′(θ₁), a real-analytic 2×2 minor of [w\_s w\_s′] that vanishes whenever w\_s ∥ w\_s′. If Δ ≡ 0 on (0,∞)², then f\_s/f\_s′ is a constant κ > 0. As θ → ∞ both tend to (CP₁e\_j)\_o = (C1)\_o/n, so κ = 1, and f\_s ≡ f\_s′ forces (CP\_k(e\_s − e\_s′))\_o = 0 for every k by linear independence of exponentials, a contradiction. So Δ is a nonzero real-analytic function, whose zero set Z\_{ss′} is closed and of measure zero (Mityagin 2020), and the exceptional set is the finite union of the Z\_{ss′}.

(c) The single datum is c·f\_s(θ); seed s′ with amount c·f\_s(θ)/f\_s′(θ) gives the same value.

(d) CP\_ke\_π(s) = CP\_kΠe\_s = CΠP\_ke\_s = CP\_ke\_s. ∎

Source-separation is weaker than observability (N = {0}). The measure-zero exception in (b2) is genuinely needed: in random tests with one measured region, f\_s/f\_s′ was not monotone in about a quarter of cases, so bad age pairs exist: generically a curve in the (θ₁, θ₂) plane, with isolated bad θ₂ for each fixed θ₁. Unknown onset under partial observation adds a parameter that genericity alone does not remove; it is open.

### 3.8 Nonlinear spread (known parameters)

Consider x′ = F(x) = −βLx + g(x) with a local reaction g(x)\_i = g\_i(x\_i), each g\_i continuously differentiable with g\_i(0) = 0, and all parameters known. Fisher–KPP is g\_i(z) = αz(1 − z), optionally minus γz. Assume the box X = [0, M]ⁿ is forward invariant and solutions from X exist for all t ≥ 0 (for Fisher–KPP, M = 1). Let Φ\_t be the flow.

**Lemma II.9.1 (strict positivity).** If x(0) ∈ X and x(0) ≠ 0, then x\_i(t) > 0 for all i and all t > 0.

*Proof.* Write g\_i(x\_i(t)) = ϱ\_i(t)x\_i(t) with ϱ\_i(t) = ∫₀¹g\_i′(σx\_i(t))dσ, continuous and bounded by some κ₀ on X. Then x′ = A(t)x with A(t) = −βL + diag(ϱ(t)), whose off-diagonal entries βw\_ij are nonnegative. Nonnegativity of x(t) is given here by forward invariance of X (for general systems of this type it follows by substituting z = e^{κt}x and Picard iteration). With κ = κ₀ + β·max degree, x\_i′ ≥ −κx\_i + βΣ\_jw\_ijx\_j ≥ −κx\_i, so x\_i(t) ≥ x\_i(t′)e^{−κ(t−t′)} for t ≥ t′. If x\_i(t₁) = 0 for some t₁ > 0, then x\_i ≡ 0 on [0, t₁], so 0 = x\_i′ ≥ βΣ\_jw\_ijx\_j ≥ 0 there and every neighbour of i also vanishes on [0, t₁]. Connectedness spreads this to all regions, contradicting x(0) ≠ 0. ∎

This is the standard strong positivity of irreducible cooperative systems (Smith 1995).

**Theorem II.9 (one snapshot, nonlinear).** If Φ\_T(ce\_s) = Φ\_T′(c′e\_s′) with T, T′ > 0 and c, c′ ∈ (0, M], then T = T′, c = c′ and s = s′.

*Proof.* Φ\_t is injective because F is locally Lipschitz: two solutions that meet at time t coincide at all earlier times. If T′ > T, then Φ\_T(ce\_s) = Φ\_T(Φ\_{T′−T}(c′e\_s′)), so ce\_s = Φ\_{T′−T}(c′e\_s′), whose entries are all positive by Lemma II.9.1, while ce\_s has a zero entry. So T = T′, and injectivity gives ce\_s = c′e\_s′. ∎

The same argument covers model H of Section 2 with known parameters when both species are observed: q′ = −ρLq − k₃∘q + k₂∘p∘q and p′ = −ρ\_pLp + k₀ − k₁∘p − k₂∘p∘q, with vector rates and ρ\_p ≥ 0, possibly different from ρ. The nonnegative orthant is invariant (p\_i′ ≥ k₀,ᵢ > 0 where p\_i = 0), p stays bounded (Step 1 of the proof of Theorem I.2), and q grows at most exponentially, so solutions are global. Given p(t), q solves a linear system with nonnegative off-diagonal entries and a diagonal bounded on each compact time interval, which suffices for the argument of Lemma II.9.1 on [0, t₁]. So q(t) > 0 entrywise for t > 0 when q(0) = ce\_s, the seed state (p\*, ce\_s), with p\* = (ρ\_pL + diag k₁)⁻¹k₀ the healthy profile, cannot equal a later state, and T, c, s follow as in Theorem II.9. Identifiability from the misfolded species alone is open.

**Proposition II.10 (low-amplitude transfer, Fisher–KPP).** For x′ = −βLx + αx(1 − x), x(0) = ce\_s with c ∈ (0, 1],


$$\lVert \Phi_T(ce_s)-ce^{\alpha T}K_{\beta T}e_s\rVert\;\le\;c^2e^{\alpha T}(e^{\alpha T}-1).$$


*Proof.* Write x′ = (αI − βL)x − αx∘x. By Duhamel, x(T) = e^{(αI−βL)T}x(0) − α∫₀ᵀe^{(αI−βL)(T−τ)}(x∘x)(τ)dτ. The operator norm of e^{(αI−βL)s} is e^{αs}, and it is entrywise nonnegative, so the same formula gives 0 ≤ x(τ) ≤ e^{(αI−βL)τ}ce\_s and ‖x(τ)‖ ≤ ce^{ατ}. Also ‖x∘x‖ ≤ ‖x‖\_∞‖x‖ ≤ ‖x‖². Hence the error is at most α∫₀ᵀe^{α(T−τ)}c²e^{2ατ}dτ = c²e^{αT}(e^{αT} − 1). ∎

The decoders of Sections 3.4–3.5 already treat the amount as unknown, so they succeed on Fisher–KPP data when ‖η‖ plus this error stays below the linear threshold for amount ce^{αT}. That threshold is of order ce^{αT}e^{−βTμ₂} for a generic pair with known age (e^{−βTμ₃} for the unknown-onset decoder on same-side pairs), so the transfer needs c(e^{αT} − 1) ≲ e^{−βTμ₂} (respectively e^{−βTμ₃}) up to network constants: it applies only while the seeded amount is exponentially small. Once regions saturate, the order in which regions fill carries the seed, closer to arrival-time and rumour-source problems (Shah and Zaman 2011; Pinto, Thiran and Vetterli 2012); whether that regime is better conditioned is open.

### 3.9 Numerical checks

The main test network has 40 regions in two 20-region halves, with dense random links within each half, homologous links between halves, sparse other cross links, and one half's weights randomly perturbed (μ₂ ≈ 0.92, μ₃ ≈ 1.28, μ\_max ≈ 13.8). The mirror check uses a separate, exactly symmetric network. Separately written scripts added random-graph tests. The scripts are in the repository given in Section 5.3.

| Check | Result |
| --- | --- |
| Theorem II.1, 2,000 random pairs of positive filters | No two seeds gave proportional snapshots |
| Theorem II.3(a)–(d), random graphs | No violations in 750 tests; noise up to 0.999 of the half-angle level never fooled the decoder |
| Theorem II.4(a), opposite-side seeds, θ = 2 to 8 | D\_θ equal, to rounding, to the middle (upper) bound of Theorem II.4(a), since the infimum over ages is approached as t → ∞, and within 1.7% of the lower bound abs(φ₂(s))e^{−θμ₂} |
| Theorem II.4(b), same-side seeds | D\_θ·e^{θμ₃} settles at about ‖R‖ (4.4×10⁻⁴ in the main network), four times the proven lower bound; over 1,167 random tests at θ ≥ θ₀ the ratio to ‖R‖e^{−θμ₃} was at least 0.95 |
| Theorem II.4(c), seeds on the cut (path graphs) | Rate μ₃ against every rival |
| Theorem II.5, mirror network | D\_θ between the bounds at θ = 1, 3, 6, close to the lower one |
| Theorem II.6 | No violations in 54 tests |
| Theorem II.7, 300 random graphs, T from 10⁻³ to 10³ | 5.48 million checks, no violations; main network: δ^a for seed 0 stayed at 0.177 to 0.182 for T = 1 to 64 while the map grew 38-fold, against proven lower bounds 0.024 to 0.102 |
| Theorem II.8, 200 random source-separating cases | Recovery from r snapshots and from two random ages never failed |
| Proposition II.10, c up to 1, T up to 3 or 4 | Error always below the bound: worst ratio 0.66 over 60 random networks with T up to 4 (script v\_misc.py), 0.89 over 150 random networks with T up to 3 (script p3.py), both with lognormal α and β |

Section 4 reports μ₂, μ₃ and the Fiedler cut of a public group connectome. Comparison with FTD subtype atrophy maps, which needs regional maps on the same atlas, was not done.

### 3.10 What is known and what appears new

Known. Epicentre inference with network-diffusion models is established empirical practice: L1-penalized estimation of the starting pattern (Torok et al. 2018), seed scans over all regions or bilateral region pairs (Pandya et al. 2019; Vogel et al. 2020), sparse source inversion (Hu et al. 2016; Maia et al. 2020), and single-snapshot inversion for a two-species tau model with onset estimates from longitudinal data (Wen, Ghafouri and Biros 2025). FTD epicentres have been found by matching patients' atrophy to healthy connectivity maps (Zhou et al. 2012; Brown et al. 2019). None of these proves uniqueness or stability for the seed. Their reported near-ties (in Brown et al. the second-ranked epicentre scored within 96.2% of the top one) are consistent with, though not evidence for, the same-side weakness of Theorem II.4(b). Graph signal processing estimates sparse heat sources and the diffusion scale jointly from one snapshot, without guarantees (Pena, Bresson and Vandergheynst 2016), and studies blind deconvolution through unknown polynomial filters without positivity (Segarra et al. 2017). Observer-based localization of diffusion sources (Zejnilovic, Gomes and Sinopoli 2013) uses, per its abstract, a linear time-varying model and links minimal observer sets to the graph's metric basis; for a wave equation on networks, Caputo, Hamdi and Knippel (2019) identify a source from two nodes at which no Laplacian eigenvector vanishes jointly (assuming simple spectrum). Theorem II.8(b1) is a special case of dynamical sampling. Strong positivity (Lemma II.9.1) is classical, and Theorem II.9 is a short consequence. Exponential ill-posedness of the backward heat equation is classical.

Not found in our search, so possibly new: the filter-blind single-snapshot uniqueness of Theorem II.1 with Remark II.1.2 (elementary, so it may be folklore); the pairwise-sharp noise thresholds and the Fiedler-side versus same-side dichotomy under unknown onset (Theorem II.4) with its persistence across scans (Theorem II.6); the mirror-pair bounds (Theorem II.5); the atrophy-versus-protein contrast (Theorem II.7); and the generic two-snapshot statement of Theorem II.8(b2). "Not found" is not proof of novelty.

### 3.11 Limits and open problems

- The model is linear diffusion on a fixed, known connectome; connectome errors are not modelled.
- Sections 3.4–3.7 use the combinatorial Laplacian. For the symmetric normalized Laplacian used by Raj et al., the constant mode is spanned by D^{1/2}1, so equal-amount snapshots of seeds with different degrees differ even as θ → ∞, and the asymptotics change. Theorem II.1 holds unchanged; the noise analysis for that operator is open.
- Noise is worst-case Euclidean. We expect, but have not proved, that random noise changes constants and not the exponential rates.
- Single-region seeds only. Multiple or spread-out seeds need a sparsity analysis.
- Open: unknown elapsed time for atrophy maps (conjecture in Section 3.6), unknown time under partial observation, the misfolded-species-only heterodimer case, quantitative asymmetry for Theorem II.5, and the saturated Fisher–KPP regime.
- Clinical reading, conditional on the model: coarse location (which side of the network's main cut) is more robust than the exact region. On the group connectome of Section 4 that cut is the hemispheric split with streamline-strength weights and nearly so with log-scaled weights. If two FTD subtype epicentres, such as frontoinsular and anterior temporal regions, fall on the same side of the cut, telling them apart from a late protein map pays the μ₃ penalty once the diffusion age exceeds θ₀ of Theorem II.4(b2) (large on the connectome of Section 4); if they fall on opposite sides, it keeps rate μ₂. Atrophy maps with known elapsed time and rate do better in either case.


## 4. The two operators on a human group connectome

We evaluated the quantities that Theorems I.3 and II.4 depend on for the group-averaged structural connectome of the Human Connectome Project (Van Essen et al. 2013) distributed with the ENIGMA Toolbox (Larivière et al. 2021): 68 cortical and 14 subcortical regions of the Desikan–Killiany atlas (Desikan et al. 2006) and 1190 edges. The ENIGMA Toolbox documentation describes the entries as log-transformed streamline strengths. The documentation does not state the base; we take the natural logarithm, which gives a plausible total of about 8.6 × 10⁶ streamlines for a 40-million-streamline tractogram; base 10 is excluded, because it would put about 4 × 10¹² streamlines on the strongest edge (and its Fiedler cut is not hemispheric). Base 2 would also give an exactly hemispheric Fiedler cut, but the strength-weight numbers below assume natural-log scaling. We used both these "log weights" and their exponentials ("strength weights"), each divided by its mean weighted degree d̄, so eigenvalues and the quantities λ\_D(S) below are in units of d̄, and diffusion ages θ correspondingly in units of 1/d̄ (raw d̄ = 205.2 for log weights and 2.09 × 10⁵ for strength weights); ratios of eigenvalues, Fiedler signs and the comparisons of doses do not depend on this normalisation. Normalised degrees range from 0.21 to 2.07 (log weights) and from 0.15 to 3.97 (strength weights). The noise results of Part II are proved for the combinatorial Laplacian used here; network-diffusion fits in the epicentre literature often use a normalised Laplacian, for which Theorem II.1 still holds but the noise rates may differ (Section 3.11). Scripts: hcp\_spectral.py and d\_theta\_check.py.

### 4.1 Fiedler cut and the two noise rates (Part II)

| Quantity | Log weights | Strength weights |
|---|---|---|
| μ₂, μ₃, μ₄ | 0.184, 0.204, 0.222 | 0.085, 0.126, 0.138 |
| μ₃/μ₂ | 1.11 | 1.48 |
| Fiedler cut vs hemispheres | one side holds all 41 left regions and 13 right regions (four cingulate regions, superior frontal, medial orbitofrontal, frontal pole and caudal middle frontal, paracentral and precuneus, cuneus and pericalcarine, and accumbens; mostly medial or midline; caudal middle frontal is lateral); the other holds the remaining 28 right regions | exactly left versus right |

With strength weights the Fiedler cut is exactly the hemispheric split; with log weights it is the split for 69 of 82 regions. Theorem II.4 says that, with unknown onset, deciding which side of the cut the seed lies on keeps the rate μ₂, while separating two candidate seeds on the same side is governed by μ₃ once the diffusion age exceeds the threshold θ₀ of Theorem II.4(b), which scales like 1/(μ₃ − μ₂). On this connectome the two rates are close, and θ₀ is large: about 196 to 233 with log weights and 82 to 121 with strength weights for the pairs below (either region taken as the seed), ages at which e^{−θ₀μ₂} is 10⁻¹⁶ to 10⁻¹⁹ (log weights) and 10⁻³ to 4·10⁻⁵ (strength weights). The asymptotic dichotomy is therefore informative here only with strength weights at large ages. At measurable ages we computed the noise distance D\_θ(s, s′) directly (the smallest distance between the snapshot of seed s and any rescaled snapshot of seed s′ at any age), relative to the size of the snapshot (D\_θ(s, s′) is computed with the first-named region as the true seed; with the roles reversed the same ordering holds at every age shown):

| Seed pair, Fiedler sides | Log weights, θ = 3 / 10 / 30 | Strength weights, θ = 3 / 10 / 30 |
|---|---|---|
| right insula vs left temporal pole, opposite | 0.33 / 0.058 / 1.1·10⁻³ | 0.70 / 0.39 / 0.074 |
| right insula vs right temporal pole, same | 0.22 / 0.033 / 5.6·10⁻⁴ | 0.47 / 0.15 / 9.2·10⁻³ |
| left insula vs left temporal pole, same | 0.24 / 0.024 / 1.1·10⁻⁴ | 0.52 / 0.17 / 9.6·10⁻³ |

So a right frontoinsular epicentre (typical of behavioural-variant FTD) and a left anterior temporal one (typical of the semantic variant; Seeley et al. 2009) are better separated than same-hemisphere pairs at every age shown: by a factor 1.4 to 10 with log weights and 1.4 to 8 with strength weights, the factor growing with age. For regions near the cut the side depends on the weighting: a right medial orbitofrontal seed lies on the left side with log weights and on the right side with strength weights.

### 4.2 Targeted clearance (Part I)

For uniform net growth r\_i = r₀ > 0, λ₀ = r₀, and Theorem I.3(c) says that extra clearance confined to a set S can stop spread only if μ\_N = r₀ − ρλ\_D(S) < 0, where λ\_D(S) is the smallest eigenvalue of the principal submatrix L\_NN of L on the untreated regions N (S acting as a perfect sink). So targeted treatment is feasible exactly when r₀/ρ < λ\_D(S):

| Treated set S | λ\_D(S), log weights | λ\_D(S), strength weights |
|---|---|---|
| right medial orbitofrontal cortex alone | 0.012 | 0.007 |
| right insula alone | 0.021 | 0.014 |
| the 12 pattern I regions of bvFTD (orbitofrontal cortex, inferior frontal gyrus, amygdala) | 0.109 | 0.052 |
| the 22 frontal-lobe regions | 0.148 | 0.081 |
| the whole left hemisphere (41 regions) | 0.157 | 0.061 |

The pattern I set is our mapping of Brettschneider et al. (2014) to the atlas: their abstract names the orbital gyri, gyrus rectus and amygdala, and their Results also place the inferior frontal gyrus in pattern I, which we map to pars orbitalis, triangularis and opercularis. Here ρ multiplies the normalised weights, so a region of average degree exports protein at rate ρ. Treating these twelve regions can stop spread only if r₀/ρ is below about 0.11 (log weights) or 0.05 (strength weights), that is, net growth below 11% or 5% of that export rate. Treating a single region requires r₀/ρ below 0.012 to 0.021 for the two regions in the table, and below 0.002 to 0.025 (log weights) or 0.002 to 0.032 (strength weights) over all 82 single regions, depending on the region. More generally, λ\_D(S) ≤ min\_{i∈N} d\_i ≤ max\_i d\_i for every proper subset S, so if r₀/ρ is at least the largest normalised degree (2.07 or 3.97 here), no treatment confined to any proper subset of regions can stop spread. Theorem I.3(b) also gives Σ\_i δ\_i ≥ n r₀ for every stopping dose when r is uniform, so no stopping dose uses less total extra clearance than the uniform one. With ρ = 1, the exact pattern I dose δ̄\*(S) per treated region and its total, against the uniform total n r₀, were:

| r₀/λ\_D(S) | Log weights: δ̄\*(S), total / uniform total | Strength weights: δ̄\*(S), total / uniform total |
|---|---|---|
| 0.25 | 0.24, 2.87 / 2.22 | 0.12, 1.39 / 1.06 |
| 0.5 | 0.69, 8.30 / 4.45 | 0.34, 4.14 / 2.11 |
| 0.9 | 5.82, 69.8 / 8.01 | 3.12, 37.4 / 3.80 |

so the targeted total is 1.3 to 2 times the uniform total well inside the feasible range and 8.7 to 9.9 times near its edge. In each case the computed dose brought the top eigenvalue to 0 within 10⁻¹⁵, and a dose 10⁻³ smaller left it positive. These numbers concern a model with uniform net growth on a healthy group connectome and illustrate the theorems; they are not predictions for patients.

## 5. Discussion

### 5.1 What is new

Part I: the targeted-dose formula and its feasibility test (Theorem I.3(c)) and the two-sided bounds on the cost of uneven net growth (Theorem I.4) are new as far as we found; the threshold principle, the global heterodimer threshold (Li and Shuai 2009) and the convexity and monotonicity facts are known and are credited where used. Part II: the filter-blind single-snapshot uniqueness, the pairwise-sharp noise thresholds, the Fiedler-side versus same-side dichotomy under unknown onset and its persistence across scans, the mirror-pair bounds, the atrophy-versus-protein contrast and the generic two-snapshot statement under partial observation were not found in our search; Theorem II.1 is elementary and may be folklore. Section 4 adds that, on a human group connectome, the Fiedler cut is the hemispheric split (exactly or nearly, depending on the weighting) and, for uniform net growth, clearance confined to the earliest-affected regions is feasible only when transport dominates growth.

### 5.2 Limitations

The models are deterministic, the network is fixed and known, transport is symmetric and clearance linear. Regional conversion and clearance rates for TDP-43 in humans have not been measured, so Part I is structural. Part II assumes worst-case Euclidean noise, a single seed region and the combinatorial Laplacian for its noise analysis. Section 4 uses a healthy-adult group connectome; patient atrophy or TDP-43 PET maps were not analysed.

### 5.3 Formalisation, data and code

Lemma II.1.1, Theorem II.1 (for an arbitrary real symmetric matrix and arbitrary filters positive at its eigenvalues, with h(L) defined through the eigendecomposition given by Mathlib's spectral theorem, and a check that this h(L) acts as h(μ) on every eigenvector with eigenvalue μ), Corollary II.1.3, Theorem II.2(a), (b) and (c) (including uniqueness of the linear solution), Lemma II.9.1 and Theorem II.9 (with each g\_i continuously differentiable on ℝ) are formalised and compiled in Lean 4 (version 4.38.0-rc2) with Mathlib (commit 28937b8), using only the standard axioms propext, Classical.choice and Quot.sound. Remark II.1.2, the facts (F1) and (F3), the list of covered observation models after Theorem II.1 (including the random-walk Laplacian), Theorems II.3 to II.8, the model-H extension after Theorem II.9, Proposition II.10 and all of Part I are not formalised; the natural next targets are the linear-algebra cores, Theorem I.3(b) and (c) and Theorem I.4(3). The dynamical parts of Part I rely on Perron–Frobenius, comparison and persistence theory, which are not yet in Mathlib in usable form. The connectome is the copy distributed with the ENIGMA Toolbox; regional FTD atrophy maps were not analysed here (openly licensed group maps exist on Zenodo). Scripts for all numerical checks and the Lean project are at https://github.com/alan-okpechi-calderon/ftd-protein-spread-papers.

## Data and acknowledgements

The group structural connectome used in Section 4 was obtained from the ENIGMA Toolbox (Larivière et al. 2021), which is distributed under the BSD 3-Clause licence and provides the matrix as derived from Human Connectome Project data (Van Essen et al. 2013). Data were provided in part by the Human Connectome Project, WU-Minn Consortium (Principal Investigators: David Van Essen and Kamil Ugurbil; 1U54MH091657) funded by the 16 NIH Institutes and Centers that support the NIH Blueprint for Neuroscience Research; and by the McDonnell Center for Systems Neuroscience at Washington University. The matrix is not redistributed with this paper; the code repository (https://github.com/alan-okpechi-calderon/ftd-protein-spread-papers) contains a script that downloads it from the ENIGMA Toolbox at a pinned commit, together with the code behind every number reported here.

## References

- [AC Immune (March 2026), first in-vivo TDP-43 PET images with ACI-19626](https://www.biospace.com/press-releases/ac-immune-presents-first-in-vivo-images-of-brain-tdp-43-pathology-from-phase-1-trial-of-pet-tracer-aci-19626-at-ad-pdtm-2026)
- Aldroubi A, Cabrelli C, Molter U, Tang S (2017), Dynamical sampling, Appl. Comput. Harmon. Anal. 42(3):378–401, doi:10.1016/j.acha.2015.08.014
- Alexandersen, Goriely, Bick (2024), Neuronal activity induces symmetry breaking in neurodegenerative disease spreading, J. Math. Biol. 89(1):3, doi:10.1007/s00285-024-02103-x.
- Allen, Bolker, Lou, Nevai (2007), Asymptotic profiles of the steady states for an SIS epidemic patch model, SIAM J. Appl. Math. 67(5):1283–1309, doi:10.1137/060672522.
- Brennan, Goriely (2025), A network aggregation model for amyloid-β dynamics and treatment of Alzheimer's diseases at the brain scale, J. Math. Biol. 90:22, doi:10.1007/s00285-024-02179-5 (preprint arXiv:2407.03905).
- Brennan, Thompson, Oliveri, Rognes, Goriely (2023), The role of clearance in neurodegenerative diseases, SIAM J. Appl. Math. (preprint bioRxiv 2022.03.31.486533).
- Brettschneider J, Del Tredici K, Irwin DJ, et al. (2014), Sequential distribution of pTDP-43 pathology in behavioral variant frontotemporal dementia (bvFTD), Acta Neuropathol. 127(3):423–439, doi:10.1007/s00401-013-1238-y. Erratum (author list): Acta Neuropathol. 129(6):929 (2015), doi:10.1007/s00401-015-1428-x.
- [Brown et al. (2019), Patient-tailored, connectivity-based forecasts of spreading brain atrophy, Neuron 104(5):856–868](https://pmc.ncbi.nlm.nih.gov/articles/PMC7012373)
- Cantrell, Cosner (2003), Spatial Ecology via Reaction-Diffusion Equations, Wiley.
- Caputo, Hamdi, Knippel (2019), Inverse source problem in a forced network, Inverse Problems 35(5):055006, doi:10.1088/1361-6420/aafcc6
- Crandall, Rabinowitz (1971), Bifurcation from simple eigenvalues, J. Funct. Anal. 8:321–340.
- Desikan RS, Ségonne F, Fischl B, et al. (2006), An automated labeling system for subdividing the human cerebral cortex on MRI scans into gyral based regions of interest, NeuroImage 31:968–980.
- Dörfler F, Bullo F (2013), Kron reduction of graphs with applications to electrical networks, IEEE Trans. Circuits Syst. I 60(1):150–163.
- Fiedler M (1973), Algebraic connectivity of graphs, Czechoslovak Math. J. 23(98):298–305, doi:10.21136/CMJ.1973.101168.
- Fornari, Schäfer, Jucker, Goriely, Kuhl (2019), Prion-like spreading of Alzheimer's disease within the brain's connectome, J. R. Soc. Interface 16:20190356.
- Gao (2019), Travel frequency and infectious diseases, SIAM J. Appl. Math. 79(4):1581–1606, doi:10.1137/18M1211957.
- Gao, Dong (2020), Fast diffusion inhibits disease outbreaks, Proc. Amer. Math. Soc. 148(4):1709–1722, doi:10.1090/proc/14868.
- Hale, Waltman (1989), Persistence in infinite-dimensional systems, SIAM J. Math. Anal. 20:388–395.
- Hu C, Hua X, Ying J, Thompson PM, El Fakhri G, Li Q (2016), Localizing sources of brain disease progression with network diffusion model, IEEE J. Sel. Topics Signal Process. 10(7):1214–1225, doi:10.1109/JSTSP.2016.2601695.
- Kato (1995), Perturbation Theory for Linear Operators, Springer.
- Larivière S, Paquola C, Park B-y, et al. (2021), The ENIGMA Toolbox: multiscale neural contextualization of multisite neuroimaging datasets, Nat. Methods 18(7):698–700, doi:10.1038/s41592-021-01186-4.
- Li, Shuai (2009), Global stability of an epidemic model in a patchy environment, Canad. Appl. Math. Quart. 17:175–187.
- Magal, Zhao (2005), Global attractors and steady states for uniformly persistent dynamical systems, SIAM J. Math. Anal. 37:251–275.
- Maia PD, Pandya S, Freeze B, Torok J, Gupta A, Zeighami Y, Raj A (2020), Origins of atrophy in Parkinson linked to early onset and local transcription patterns, Brain Commun. 2(2):fcaa065
- Mityagin (2020), The zero set of a real analytic function, Math. Notes 107(3):529–530, doi:10.1134/S0001434620030189
- Okpechi Calderón A, Arrival times of misfolded-protein spread on brain networks (companion paper, in preparation).
- [Pandya S, et al. (2019), Predictive model of spread of Parkinson's pathology using network diffusion, NeuroImage 192:178–194](https://pmc.ncbi.nlm.nih.gov/articles/PMC7180066)
- Pena, Bresson, Vandergheynst (2016), Source localization on graphs via ℓ1 recovery and spectral graph theory, IEEE 12th Image, Video, and Multidimensional Signal Processing Workshop (IVMSP), doi:10.1109/IVMSPW.2016.7528230
- Pinto PC, Thiran P, Vetterli M (2012), Locating the source of diffusion in large-scale networks, Phys. Rev. Lett. 109:068702, doi:10.1103/PhysRevLett.109.068702.
- Preciado, Zargham, Enyioha, Jadbabaie, Pappas (2013), Optimal vaccine allocation to control epidemic outbreaks in arbitrary networks, arXiv:1303.3984.
- Preciado, Zargham, Enyioha, Jadbabaie, Pappas (2014), Optimal resource allocation for network protection against spreading processes, IEEE Trans. Control Netw. Syst. 1:99–108.
- [Raj, Kuceyeski, Weiner (2012), A network diffusion model of disease progression in dementia, Neuron 73(6):1204–1215](https://pmc.ncbi.nlm.nih.gov/articles/PMC3623298)
- Seeley WW, Crawford RK, Zhou J, Miller BL, Greicius MD (2009), Neurodegenerative diseases target large-scale human brain networks, Neuron 62:42–52.
- [Segarra, Mateos, Marques, Ribeiro (2017), Blind identification of graph filters, IEEE Trans. Signal Process. 65(5):1146–1159](https://www.hajim.rochester.edu/ece/sites/gmateos/pubs/blindid/BLINDID_TSP.pdf)
- Shah D, Zaman T (2011), Rumors in a network: who's the culprit?, IEEE Trans. Inf. Theory 57(8):5163–5181, doi:10.1109/TIT.2011.2158885.
- Smith (1995), Monotone Dynamical Systems, AMS.
- Thompson TB, Chaggar P, Kuhl E, Goriely A (2020), Protein-protein interactions in neurodegenerative diseases: a conspiracy theory, PLoS Comput. Biol. 16(10):e1008267, doi:10.1371/journal.pcbi.1008267.
- Tien, Shuai, Eisenberg, van den Driessche (2015), Disease invasion on community networks with environmental pathogen movement, J. Math. Biol. 70:1065–1092.
- [Torok et al. (2018), A method for inferring regional origins of neurodegeneration, Brain 141(3):863–876](https://academic.oup.com/brain/article/141/3/863/4835386)
- van den Driessche, Watmough (2002), Reproduction numbers and sub-threshold endemic equilibria, Math. Biosci. 180:29–48.
- Van Essen DC, Smith SM, Barch DM, et al. (2013), The WU-Minn Human Connectome Project: an overview, NeuroImage 80:62–79.
- [Vogel JW, et al. (2020), Spread of pathological tau proteins through communicating neurons in human Alzheimer's disease, Nature Communications 11:2612](https://pmc.ncbi.nlm.nih.gov/articles/PMC7251068)
- Wang, Zhao (2004), An epidemic model in a patchy environment, Math. Biosci. 190:97–112.
- Wen, Ghafouri, Biros (2025), A single-snapshot inverse solver for two-species graph model of tau pathology spreading in human Alzheimer's disease, Brain Inform. 12:18, doi:10.1186/s40708-025-00264-z
- [Zejnilovic, Gomes, Sinopoli (2013), Network observability and localization of the source of diffusion based on a subset of nodes, Allerton, 847–852](https://api.crossref.org/works/10.1109/allerton.2013.6736613)
- Zhao (2017), Dynamical Systems in Population Biology, 2nd ed., Springer.
- [Zhou et al. (2012), Predicting regional neurodegeneration from the healthy brain functional connectome, Neuron 73(6):1216–1227](https://pmc.ncbi.nlm.nih.gov/articles/PMC3361461)
