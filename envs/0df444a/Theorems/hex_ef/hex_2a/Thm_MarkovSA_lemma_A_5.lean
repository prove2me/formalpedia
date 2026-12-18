-- Prove2me | Theorems.hex_ef.hex_2a.Thm_MarkovSA_lemma_A_5
-- name    : MarkovSA.lemma_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-10-31T09:52:39.916016+00:00
-- url     : https://prove2.me/theorems/ef2a2996-b752-4dd2-b8d1-7f29f68f11c1
-- title:
--   Lemma A.5 — the discretization term $T_4$
-- statement:
--   Throughout, $E$ is a finite-dimensional real space with the contraction norm $\|\cdot\|_c$, $(x_k)$ are the iterates of Algorithm (6) run with positive stepsizes $(\alpha_k)$ satisfying Condition A.1, Assumptions 2.1–2.4 hold (the chain being Markov relative to a filtration to which the iterates are adapted), $(\|\cdot\|_s,L,\ell_{cs},u_{cs},\theta)$ are admissible smoothing data, $M$ is the generalized Moreau envelope, $u_{cm}^2=1+\theta u_{cs}^2$, $\ell_{cm}^2=1+\theta\ell_{cs}^2$, $A=A_1+A_2+1$, $B=B_1+B_2$, and $t_k=t_{\alpha_k}$.
--
--   **Lemma A.5.** For any $k\ge0$, almost surely,
--
--   $$
--   T_4\le\frac{2LA^2u_{cm}^2\alpha_k^2}{\theta\ell_{cs}^2}M(x_k-x^*)+\frac{L\alpha_k^2}{\theta\ell_{cs}^2}(A\|x^*\|_c+B)^2.
--   $$
--
--   Differences from the source:
--   - reading: $\{Y_k\}$ is a Markov chain and $\{w_k\}$ a random process; their joint law is not stated → $Y$ is Markov with matrix $P$ relative to a filtration $\mathcal G$ to which $Y$ and the iterates are adapted; reason: the proof (p.34) conditions the chain on past iterates; with $w\equiv0$ the natural filtration of $Y$ qualifies
--   - reading: initial estimate $x_0$ → a fixed vector $x_0$; the law of $Y_0$ is arbitrary; reason: $c_1$ contains $\|x_0\|_c$ and part (1) bounds $\|x_k-x^*\|_c^2$ a.s. by a constant
--   - encoding: unique stationary distribution $\mu$ → $\mu$ stationary; uniqueness not assumed; reason: uniqueness follows from the geometric decay of Assumption 2.3
--   - encoding: $\mathbb R^d$ with an arbitrary norm $\|\cdot\|_c$ → a finite-dimensional real normed space $E$ with its norm; reason: the same spaces up to linear isometry; $d$ does not appear in the statement
--   - reading: $\|\cdot\|_s$, $\ell_{cs}$, $u_{cs}$, $\theta$ 'properly chosen' → any smoothing data meeting the conditions of p.24; reason: the paper fixes one such choice without specifying it; the claim holds for each
--   - generalization: $\|w_k\|_c\le A_2\|x_k\|_c+B_2$ (no qualifier) → the same bound almost surely; reason: a pathwise bound implies the almost-sure one, so the statement specializes to the source's
--   - encoding: $\{w_k\}$ a random process → each $w_k$ measurable; reason: needed for $\mathbb E[w_k\mid\mathcal F_k]$ to be defined; it excludes only undefined cases
--   - reading: a stepsize sequence $\{\alpha_k\}$ (Condition A.1 states no sign) → $\alpha_k>0$ for every $k$; reason: stepsizes are positive throughout the paper ($\alpha/(k+h)^\xi$ with $\alpha,h>0$)
--   - encoding: $\langle\nabla M(x),v\rangle$ → the Fréchet derivative of $M$ at $x$ applied to $v$; reason: Lean's derivative; same value
--   - encoding: $u_{cm}^2$ → $1+\theta u_{cs}^2$; reason: definition of $u_{cm}$
--   - reading: $\ell_{cs}\|\cdot\|_c\le\|\cdot\|_c\le u_{cs}\|\cdot\|_s$ (as printed, p.24) → $\ell_{cs}\|\cdot\|_s\le\|\cdot\|_c\le u_{cs}\|\cdot\|_s$; reason: the left norm is a misprint: read literally it only says $\ell_{cs}\le1$, while pp.30 and 34 use $\|\cdot\|_s\le\|\cdot\|_c/\ell_{cs}$
--   - encoding: the norm $\|\cdot\|_s$ → a function with the norm axioms; reason: same objects
--   - encoding: $M(x)=\min_u\{\dots\}$ → the infimum of the same objective; reason: the objective is nonnegative and the minimum is attained; same value
-- source:
--   Chen, Maguluri, Shakkottai & Shanmugam, A Lyapunov Theory for Finite-Sample Guarantees of Markovian Stochastic Approximation, arXiv:2102.01567v4, Lemma A.5, p.27

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_19.hex_3f.Def_MarkovSA_Fbar
import Definitions.hex_e2.hex_14.Def_MarkovSA_saIter
import Definitions.hex_d0.hex_36.Def_MarkovSA_sigmaF
import Definitions.hex_bc.hex_f9.Def_MarkovSA_IsMarkovWrt
import Definitions.hex_54.hex_d1.Def_MarkovSA_Assumption21
import Definitions.hex_e2.hex_95.Def_MarkovSA_Assumption22
import Definitions.hex_21.hex_7c.Def_MarkovSA_Assumption23
import Definitions.hex_a3.hex_d2.Def_MarkovSA_Assumption24
import Definitions.hex_b9.hex_07.Def_MarkovSA_IsSAInstance
import Definitions.hex_a8.hex_7b.Def_MarkovSA_IsNormFun
import Definitions.hex_55.hex_27.Def_MarkovSA_IsSmoothNorm
import Definitions.hex_21.hex_fb.Def_MarkovSA_IsSmoothingData
import Definitions.hex_3f.hex_b2.Def_MarkovSA_phi1
import Definitions.hex_7a.hex_de.Def_MarkovSA_phi2
import Definitions.hex_ff.hex_78.Def_MarkovSA_phi3
import Definitions.hex_b6.hex_06.Def_MarkovSA_Aconst
import Definitions.hex_31.hex_e2.Def_MarkovSA_Bconst
import Definitions.hex_32.hex_cb.Def_MarkovSA_c1
import Definitions.hex_f8.hex_b5.Def_MarkovSA_c2
import Definitions.hex_8b.hex_30.Def_MarkovSA_stepMix
import Definitions.hex_19.hex_0d.Def_MarkovSA_winSum
import Definitions.hex_d0.hex_c7.Def_MarkovSA_Kidx
import Definitions.hex_5d.hex_b1.Def_MarkovSA_ConditionA1
import Definitions.hex_8a.hex_c5.Def_MarkovSA_polyStep
import Definitions.hex_2f.hex_77.Def_MarkovSA_Admissible
import Definitions.hex_86.hex_66.Def_MarkovSA_moreauM
import Definitions.hex_d6.hex_53.Def_MarkovSA_T4
open MeasureTheory

namespace MarkovSA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Lemma A.5** (Chen, Maguluri, Shakkottai & Shanmugam, arXiv:2102.01567v4, §A.1.2, p.27). For any `k ≥ 0`,
`T₄ ≤ (2LA²u_cm²α_k²/(θℓ_cs²)) M(x_k − x*) + (Lα_k²/(θℓ_cs²))(A‖x*‖_c + B)²`, where
`T₄ = (Lα_k²/(2θ))‖F(x_k, Y_k) − x_k + w_k‖_s²` (Eq. (17)).

The standing hypotheses are those of Theorem A.1 (p.24): Assumptions 2.1–2.4 (`IsSAInstance`, `Assumption23`),
the smoothing data of p.24 (`IsSmoothingData`), and Condition A.1 for the positive stepsizes `α`. The bound holds almost surely. -/
theorem lemma_A_5 (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) :
    ∀ k : ℕ, ∀ᵐ ω ∂Pr, T4 s L θ F α (saIter F α x₀ Y w) Y w k ω ≤
      2 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        L * α k ^ 2 / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by sorry

end MarkovSA
