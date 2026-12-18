-- Prove2me | Theorems.hex_f1.hex_3d.Thm_PersuasionStopping_theorem_5
-- name    : PersuasionStopping.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:06.959802+00:00
-- url     : https://prove2.me/theorems/f13da6c1-4dd8-585e-9bb5-d75ab213b4f7
-- title:
--   Theorem 5 — first-order characterization for the continuum: (FOC-C), (OC-C), (MPS) and complementary slackness imply g solves (R1)
-- statement:
--   Let $g\in\Delta_{\mu_0}$. If there exist $\Lambda\in B(T^\circ)$, a convex function $\Gamma$ on $[0,1]$, continuous on $[0,1]$ (with second-derivative measure $d^2\Gamma$), and a selection of subgradients $U'_m(\hat m_\tau,\tau)$ such that $l_{g,\Lambda,\Gamma}(m,t)\le0$ on $M\times T$ with equality at every point of the support of $g$ (FOC-C), $g$ satisfies (OC-C) and (MPS), and $L(g,\Lambda,\Gamma)=E_g[V(m,\tau)]$, then $g$ solves (R1).
--
--   Differences from the source:
--   - generalization: m̂_τ = E_g[m | τ′ > τ] (undefined when nothing continues) → m̂_τ any point of [0,1] when g(τ′ > τ) = 0, with s(τ) a subgradient there; reason: the hypothesis allows more selections, so the Lean theorem implies the printed one
--   - encoding: d²Γ, "a positive measure" → a measure ν on (0,1) with ν((a,b]) = Γ′₊(b) − Γ′₊(a); reason: the Stieltjes measure of the right derivative of a convex Γ
--   - reading: C, "a time-invariant convex function" → Γ : ℝ → ℝ convex on [0,1]; reason: time-invariant only says Γ depends on m alone
--   - reading: C, convex functions on [0,1] "whose second derivative (a positive measure)" is the multiplier → Γ convex and continuous on [0,1]; reason: an upward jump of Γ at an endpoint has no positive-measure second derivative and is invisible to the (MPS) term, and the proof's identity ∫(MPS slack) d²Γ = ∫Γ dµ0 − ∫Γ dg (p. 44) needs continuity at 0 and 1; without it the statement is false (Γ = 1{m = 1}, V = 1{m = 1}, U = 0, Λ = 0, µ0 = ½δ0 + ½δ1, g = δ(1/2, 0))
--   - encoding: complementary slackness and the selection → integrability of both slack terms and of the selection's terms against Λ; reason: keeps the integrals from taking Lean's default value 0
--   - reading: equality on the support of g → at every point of the topological support; reason: as in Theorem 1
--   - encoding: continuum: U, V functions of the posterior mean → ContModel with U, V : ℝ → ℝ → ℝ on [0,1] × T, bounded, Borel, U(·,t) convex, U(m,·) nonincreasing (ContModel.Standing); reason: §5.1: the flow utilities are linear in the state (p. 17); the §2.1 properties carry over
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 5, p. 18

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 5** (First-order characterization for the continuum; arXiv:2406.12278v4, Theorem 5,
p. 18). A joint distribution `g ∈ Δ_{μ0}` solves (R1) if there exist `Λ ∈ B(T°)`, a time-invariant
convex function `Γ` on `[0, 1]` (continuous on `[0, 1]`, with second-derivative measure `ν = d²Γ`;
the paper's class `C` of convex functions whose second derivative is a positive measure), and a
selection of
subgradients such that `l_{g,Λ,Γ}(m, t) ≤ 0` with equality on the support of `g` (FOC-C), `g`
satisfies (OC-C) and (MPS), and the complementary slackness condition
`L(g, Λ, Γ) = E_g[V(m, τ)]` holds. -/
theorem theorem_5 (C : ContModel) (hC : C.Standing) (g : Measure (ℝ × ℝ)) (Λ ν : Measure ℝ)
    (Γ mhat s : ℝ → ℝ) (hg : C.InDeltaMu0 g) (hΛ : C.IsMultiplier Λ)
    (hΓ : ConvexOn ℝ (Icc 0 1) Γ) (hΓc : ContinuousOn Γ (Icc 0 1))
    (hν : ContModel.IsSecondDerivMeasure Γ ν)
    (hsel : C.IsSelectionC g Λ mhat s) (hfoc : C.FOCC g Λ Γ mhat s) (hocc : C.OCC g)
    (hmps : C.MPS g) (hcs : C.ComplSlackC g Λ ν) :
    C.SolvesR1 g := by sorry

end PersuasionStopping
