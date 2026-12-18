-- Prove2me | Theorems.hex_dd.hex_f4.Thm_PersuasionStopping_lemma_7
-- name    : PersuasionStopping.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:54.102482+00:00
-- url     : https://prove2.me/theorems/ddf41583-508c-5013-bc5b-fc9bdfa6d082
-- title:
--   Lemma 7 — mean projections of Bayes-plausible belief-time distributions are exactly the (MPS)-feasible g ∈ Δ_{μ0} (corrected: E_f[μ] = μ0 assumed)
-- statement:
--   Let $\Theta=[0,1]$. (i) For every distribution $f$ over $\Delta(\Theta)\times T$ with $E_f[\mu]=\mu_0$, the distribution $g$ over $M\times T$ defined by (3), $P_{(m,t)\sim g}(m\in B_M,t\in B_T)=P_{(\mu,t)\sim f}(E_\mu[\theta]\in B_M,t\in B_T)$, lies in $\Delta_{\mu_0}$ and satisfies (MPS). (ii) Conversely, for every $g\in\Delta_{\mu_0}$ satisfying (MPS) there is a distribution $f$ over $\Delta(\Theta)\times T$ with $E_f[\mu]=\mu_0$ such that (3) holds.
--
--   Differences from the source:
--   - correction: "Fix a distribution f over ∆(Θ)×T" (any f) → f with E_f[μ] = μ0; reason: counterexample to the printed forward direction: μ0 = δ_0, f = δ_(δ_1, 0) gives g = δ_(1,0) with mean 1 ≠ 0 = E_{μ0}[θ], so g ∉ ∆_{μ0}; the proof calls the marginal "a mean-preserving contraction of µ0" and Lemma 6 applies the lemma to f ∈ ∆_{μ0} (DISPROOF.md)
--   - generalization: the converse gives "a distribution f over ∆(Θ)×T" → f with E_f[μ] = μ0; reason: the proof constructs E[μ̃] = μ0 and Lemma 6 needs it; the printed conclusion follows
--   - encoding: distributions over ∆([0,1]) × T → measures on Measure ℝ × ℝ (Giry σ-algebra), almost surely on probability measures carried by [0,1] and times in T; reason: beliefs as measures; E_f[μ] = μ0 is ∫ μ(B) df = μ0(B) for every Borel B
--   - encoding: the setting of §5.1 → Tbar > 0 and μ0 a probability measure on [0,1] as hypotheses; reason: U, V do not enter the lemma
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Lemma 7, p. 32

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Lemma 7** (arXiv:2406.12278v4, Lemma 7, p. 32; corrected). Fix a distribution `f` over
`Δ(Θ) × T` (`Θ = [0, 1]`) with `E_f[μ] = μ0`, and let `g` over `M × T` be defined by (3):
`P_{(m,t)∼g}(m ∈ B_M, t ∈ B_T) = P_{(μ,t)∼f}(E_μ[θ] ∈ B_M, t ∈ B_T)`. Then `g ∈ Δ_{μ0}` and `g`
satisfies (MPS). Conversely, for every `g ∈ Δ_{μ0}` satisfying (MPS) there exists a distribution `f`
over `Δ(Θ) × T`, with `E_f[μ] = μ0`, such that (3) holds. -/
theorem lemma_7 (C : ContModel) (hT : 0 < C.Tbar) (hμ0 : IsProbabilityMeasure C.μ0)
    (hμ0s : C.μ0 (Icc 0 1)ᶜ = 0) :
    (∀ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f →
      C.InDeltaMu0 (meanProj f) ∧ C.MPS (meanProj f)) ∧
    ∀ g : Measure (ℝ × ℝ), C.InDeltaMu0 g → C.MPS g →
      ∃ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f ∧ meanProj f = g := by sorry

end PersuasionStopping
