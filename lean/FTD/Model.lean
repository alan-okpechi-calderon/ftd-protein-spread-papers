/-
  Paper 1 ("Arrival times of misfolded-protein spread on brain networks"):
  shared definitions for the formalisation of Theorems 1 and 2.

  Conventions (choices made for the formalisation, documented in README):
  * `V` is a finite type of regions, `w i j ≥ 0` the coupling from `j` to `i`, `w i i = 0`.
  * The reaction `f : ℝ → ℝ` is globally Lipschitz (the paper extends `f` linearly outside
    `[0,1]`, which is globally Lipschitz), satisfies (H) on `[0,1]`:
    `f ∈ C^{1,1}([0,1])` (one-sided derivative `f'` on `[0,1]`, `f'` Lipschitz on `[0,1]`),
    `f 0 = f 1 = 0`, `f > 0` on `(0,1)`, `α := f' 0 > 0`.
  * A solution of (1) is a function `u : ℝ → V → ℝ` with `u 0 = χ` and
    `HasDerivWithinAt u (F γ (u t)) (Ici 0) t` for all `t ≥ 0`.
  * Seed amplitudes use the scalar solutions `U s` of `U' = f U`, `U 0 = χ s` (on `[0,∞)`).
  * The hop distance is defined through positivity of entries of powers of the weight matrix.
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Real Filter Topology MeasureTheory Set

namespace FTD.Net

/-- A finite weighted digraph: `w i j` is the coupling from region `j` to region `i`. -/
structure Graph (V : Type*) where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  diag : ∀ i, w i i = 0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In-degree `δ_i = Σ_j w_ij`. -/
noncomputable def Graph.deg (G : Graph V) (i : V) : ℝ := ∑ j, G.w i j

/-- The weight matrix. -/
def Graph.mat (G : Graph V) : Matrix V V ℝ := Matrix.of G.w

/-- A reaction satisfying (H) on `[0,1]` and globally Lipschitz on `ℝ`. -/
structure Reaction where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  lip : NNReal
  f_lip : LipschitzWith lip f
  hasDeriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Icc 0 1) u
  f'_lip : ∃ C : NNReal, LipschitzOnWith C f' (Icc 0 1)
  f_zero : f 0 = 0
  f_one : f 1 = 0
  f_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f u
  α_pos : 0 < f' 0

/-- `α = f'(0)`. -/
def Reaction.α (R : Reaction) : ℝ := R.f' 0

/-- The vector field of (1): `F_i(u) = γ Σ_j w_ij (u_j − u_i) + f(u_i)`. -/
noncomputable def field (G : Graph V) (R : Reaction) (γ : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => γ * ∑ j, G.w i j * (x j - x i) + R.f (x i)

/-- `u` solves (1) on `[0,∞)` with initial value `χ`. -/
def IsSol (G : Graph V) (R : Reaction) (γ : ℝ) (χ : V → ℝ) (u : ℝ → V → ℝ) : Prop :=
  u 0 = χ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (field G R γ (u t)) (Ici 0) t

/-- The linearised model: `f(u)` replaced by `α u`. -/
noncomputable def linField (G : Graph V) (R : Reaction) (γ : ℝ) (x : V → ℝ) : V → ℝ :=
  fun i => γ * ∑ j, G.w i j * (x j - x i) + R.α * x i

def IsLinSol (G : Graph V) (R : Reaction) (γ : ℝ) (χ : V → ℝ) (u : ℝ → V → ℝ) : Prop :=
  u 0 = χ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (linField G R γ (u t)) (Ici 0) t

/-- Admissible seed data: `S` nonempty, `χ s ∈ (0,1]` on `S`, `χ = 0` off `S`. -/
structure Seeds (V : Type*) where
  S : Finset V
  χ : V → ℝ
  nonempty : S.Nonempty
  pos : ∀ s ∈ S, 0 < χ s
  le_one : ∀ s ∈ S, χ s ≤ 1
  zero : ∀ i ∉ S, χ i = 0

/-- `m` is reached from `S` by a chain of length exactly `k` (some walk weight positive). -/
def Reach (G : Graph V) (S : Finset V) (k : ℕ) (m : V) : Prop :=
  ∃ s ∈ S, 0 < (G.mat ^ k) m s

open Classical in
/-- Hop distance `d(m)` (meaningful when `m` is reachable). -/
noncomputable def hop (G : Graph V) (S : Finset V) (m : V) : ℕ :=
  if h : ∃ k, Reach G S k m then Nat.find h else 0

/-- Weighted chain sum `Σ_s a_s (W^k)_{ms}` (for `k = d(m)` these are the shortest chains). -/
noncomputable def chainSum (G : Graph V) (S : Finset V) (a : V → ℝ) (k : ℕ) (m : V) : ℝ :=
  ∑ s ∈ S, a s * (G.mat ^ k) m s

/-- The scalar seed solution: `U' = f(U)` on `[0,∞)`, `U 0 = x₀`. -/
def IsScalarSol (R : Reaction) (x₀ : ℝ) (U : ℝ → ℝ) : Prop :=
  U 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt U (R.f (U t)) (Ici 0) t

/-- Seed amplitude `A = ∫₀^∞ e^{−αt} U(t) dt`. -/
noncomputable def amp (R : Reaction) (U : ℝ → ℝ) : ℝ := ∫ t in Ioi 0, exp (-R.α * t) * U t

/-- `κ(u) = ∫₀^u (1/f(v) − 1/(αv)) dv` and `h(u) = (1/α) log u + κ(u)`. -/
noncomputable def κ (R : Reaction) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, (1 / R.f v - 1 / (R.α * v))

noncomputable def hfun (R : Reaction) (u : ℝ) : ℝ := (1 / R.α) * Real.log u + κ R u

/-- `c_d = d^{d−2}/(d−1)!`. -/
noncomputable def cconst (d : ℕ) : ℝ := (d : ℝ) ^ ((d : ℤ) - 2) / ((d - 1).factorial : ℝ)

/-- First hitting time of level `θ` (on `[0,∞)`). -/
noncomputable def hitTime (θ : ℝ) (u : ℝ → V → ℝ) (m : V) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ θ ≤ u t m}

/-- `L(γ) = log(1/γ)`. -/
noncomputable def Lg (γ : ℝ) : ℝ := Real.log (1 / γ)

/-- Right-hand side of Theorem 1 (without `o(1)`). -/
noncomputable def thm1RHS (R : Reaction) (θ W : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (d / R.α) * Lg γ - ((d - 1 : ℝ) / R.α) * Real.log (Lg γ) - (1 / R.α) * Real.log W
    + hfun R θ + ((d - 1 : ℝ) / R.α) * Real.log R.α - (1 / R.α) * Real.log (cconst d)

/-- Right-hand side of Theorem 2 (without `o(1)`). -/
noncomputable def thm2RHS (R : Reaction) (θ Wχ : ℝ) (d : ℕ) (γ : ℝ) : ℝ :=
  (d / R.α) * Lg γ - (d / R.α) * Real.log (Lg γ) - (d / R.α) * Real.log (d / R.α)
    + (1 / R.α) * Real.log (θ * (d.factorial : ℝ) / Wχ)

/-! ### Quantities of §4.1 (for a trajectory `u`) -/

/-- `E_i(t) = e^{−αt} u_i(t)`. -/
noncomputable def Ef (R : Reaction) (u : ℝ → V → ℝ) (i : V) (t : ℝ) : ℝ :=
  exp (-R.α * t) * u t i

/-- `Z_i(t) = ∫₀ᵗ E_i`. -/
noncomputable def Zf (R : Reaction) (u : ℝ → V → ℝ) (i : V) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, Ef R u i r

/-- The drive `a_i(t) = γ Σ_j w_ij Z_j(t)`. -/
noncomputable def drive (G : Graph V) (R : Reaction) (γ : ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    ℝ := γ * ∑ j, G.w i j * Zf R u j t

/-- `ρ_i(t) = a_i(t) e^{αt}`. -/
noncomputable def rhof (G : Graph V) (R : Reaction) (γ : ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    ℝ := drive G R γ u i t * exp (R.α * t)

/-- `s_i = inf{t ≥ 0 : u_i(t) ≥ η}` (the time `u_i` first reaches `η`). -/
noncomputable def firstTime (η : ℝ) (u : ℝ → V → ℝ) (i : V) : ℝ := hitTime η u i

end FTD.Net
