# Network models of misfolded-protein spread in frontotemporal dementia: two papers

Alan Okpechi Calderón · manuscript drafts, 30 December 2026

## Papers

1. **Arrival times of misfolded-protein spread on brain networks: a sharp asymptotic law and the logarithmic delay missed by linearisation** (`paper1/`).
   Proves a sharp asymptotic law, up to o(1) as transport γ → 0, for the time at which each reachable brain region is reached in a network Fisher–KPP model, and shows that the linearised model predicts every such arrival too early by a time that grows like (1/α) log log(1/γ).

2. **Whether and where: spectral thresholds and seed identifiability for network models of misfolded-protein spread** (`paper2/`).
   Proves that whether a seed of misfolded protein dies out or spreads on a connected brain network is decided by the top eigenvalue of the growth–transport matrix, gives the smallest sufficient dose of extra clearance confined to chosen regions and when such a dose exists, and, for linear network diffusion, shows when the region where spread started can be recovered from whole-brain snapshots, without noise and with noise.

Each paper is given as Markdown (`.md`, the source), Word (`.docx`) and PDF (`.pdf`). The Word and PDF files are built from the Markdown with `tools/build_paper.sh` (pandoc and XeLaTeX).

`lean/` holds a Lean 4 (Mathlib) formalisation, using only the standard axioms (see `lean/README.md`). For paper 1, Theorems 1 and 2 and Corollary 3 are proved in full. For paper 2, the identifiability results Lemma II.1.1, Theorem II.1, Corollary II.1.3, Theorem II.2(a)–(c) (with uniqueness of the linear solution), Lemma II.9.1 and Theorem II.9 are proved; the rest of paper 2 (including Part I, Theorems II.3–II.8 and Proposition II.10; the full list is in paper 2 Section 5.3) is proved on paper only, as paper 2 Section 5.3 states.

## Code

`code/` holds the Python scripts that produce the numbers in both papers, laid out so that their relative paths work. Run each with `python3 -I <script> [args]` (numpy and scipy; a few checks use sympy or mpmath).

The connectome data are not copied into this repository. Fetch them first:

```
python3 -I code/paper/data/fetch_connectome.py
```

This downloads the Human Connectome Project DK-82 group structural connectome distributed with the ENIGMA Toolbox (pinned commit) into `code/paper/data/`. See *Data sources and acknowledgements* below.

Below, `<struct>` and `<labels>` are `code/paper/data/hcp_dk82_struct.csv` and `code/paper/data/hcp_dk82_labels.csv`; `log` uses the weights as distributed and `exp` undoes the log scaling. `t4_new.py` and `t3_graph8.py` write `W10.npy` / `W8.npy` into the current directory.

### Paper 1
- §5 path table, 8-node table, linear model: `code/paper/code/run2.py`, `run3.py`, `t2_path8.py`, `t4_new.py`; second solver: `code/paper/referee/r3/t3_graph8.py`.
- Proposition 4 exact check: `code/paper/code/cd_check.py`.
- §6.2 table and gaps: `code/paper/code/sec6.py <struct> <labels> {log|exp} accuracy`; correlations with root-finding: `code/paper/code/final_check/indep62.py <struct> <labels> {log|exp} 0.1,0.01,0.001,0.0001`.
- §6.3 staging, pair permutation, Holm, hop-only p: `code/paper/code/sec6.py <struct> <labels> {log|exp} order` and `code/paper/code/final_check/indep63.py <struct> <labels>`; symmetric seed null: `code/paper/code/final_check/symnull.py <struct> <labels> 1.0,0.5,0.25,0.15,0.10` (output `symnull_all.txt`); mapping sensitivity: `code/paper/code/final_check/mapsens.py <struct> <labels>`; finite-γ staging: `code/paper/code/final_check/simstage.py <struct> <labels> {log|exp} <gammas>`.
- Appendix A: `code/paper/code/check_brunet_derrida.py`, `check_putra_ansatz.py`.
- Stored outputs: `code/paper/data/sec6_*.txt`, `check_new.txt`, `check_path8.txt`.

### Paper 2
- Part I numerical checks: `code/ftd-clearance/code/check.py`, `fo.py`; random reruns: `code/paper2/code/final_check/rand13.py`, `p14.py`, `p15.py`, `extra.py`.
- Part II numerical checks: `code/seed-recovery/scripts/check1.py`, `check2.py`, `check3.py`; `code/seed-recovery/referee-scripts/referee1/t34_bounds.py`; `code/seed-recovery/referee-scripts/referee2/v_misc.py`, `v_atrophy9.py`, `v_thm7.py`, `v_sec9.py`; `code/paper2/code/final_check/p2.py`, `p2b.py`, `p3.py`.
- Section 4: `code/paper2/code/hcp_spectral.py <struct> <labels>` (output `hcp_spectral_results.txt`), `code/paper2/code/d_theta_check.py`; independent checks: `code/paper2/code/final_check/indep.py`, `base10.py`.

## Data sources and acknowledgements

The connectome is the group-averaged HCP structural connectivity matrix on the Desikan–Killiany atlas (68 cortical and 14 subcortical regions) distributed with the ENIGMA Toolbox (Larivière et al. 2021, Nat. Methods 18:698–700), fetched from https://github.com/MICA-MNI/ENIGMA at commit 4f4ff060aed4ce66e181988116385d5a21b47cd8. The ENIGMA Toolbox is released under the BSD 3-Clause licence. The matrix is derived from Human Connectome Project data (Van Essen et al. 2013, NeuroImage 80:62–79), and its use is also subject to the HCP data use terms. The matrix is not copied into this repository.

Data were provided in part by the Human Connectome Project, WU-Minn Consortium (Principal Investigators: David Van Essen and Kamil Ugurbil; 1U54MH091657) funded by the 16 NIH Institutes and Centers that support the NIH Blueprint for Neuroscience Research; and by the McDonnell Center for Systems Neuroscience at Washington University.

The post-mortem staging used in paper 1, Section 6, is taken from the published patterns of Brettschneider et al. (2014), as described there; no patient-level data are used anywhere.

## Licence

- **Papers** (`paper1/`, `paper2/`: the `.md`, `.docx` and `.pdf` files): Creative Commons Attribution 4.0 International (CC BY 4.0); see `LICENSE-papers`.
- **Code, Lean and other repository files** (`code/`, `lean/`, `tools/`, this README): MIT licence; see `LICENSE`.
- **Connectome data:** not part of this repository and not covered by either licence; it keeps the ENIGMA Toolbox and HCP terms described above. The stored outputs in `code/` (for example `sec6_*.txt`, `hcp_spectral_results.txt`) hold summary numbers computed from that matrix, not the matrix itself.
