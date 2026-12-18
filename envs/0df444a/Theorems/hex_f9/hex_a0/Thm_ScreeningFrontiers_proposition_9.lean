-- Prove2me | Theorems.hex_f9.hex_a0.Thm_ScreeningFrontiers_proposition_9
-- name    : ScreeningFrontiers.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:14.256791+00:00
-- url     : https://prove2.me/theorems/f9a05930-4564-5e2a-9d0e-01fb7f8cddcd
-- title:
--   Proposition 9 — uniform vs discriminatory pricing regulation
-- statement:
--   Regulating a data-rich monopolist with total surplus $S(\theta,t)=\theta-c(\theta,t)>0$ ($C^1$, $c$ strictly decreasing in $t$), consumer values $\theta\sim G$, any probability distribution on $[\underline\theta,\overline\theta]$, cost types with an admissible distribution, objective $E[CS+T]+\alpha E[\Pi-T]$, $\alpha\in[0,1]$. If $S$ is log-submodular, some uniform pricing regulation is optimal among all IC and IR regulations; if $S$ is log-supermodular, some discriminatory pricing regulation is.
--
--   Differences from the source:
--   - encoding: randomization device r → r ∼ U[0,1] independent of θ; reason: any atomless device generates every trade probability
--   - reading: "uniform (discriminatory) pricing regulations are optimal" → some regulation of the class is optimal among all IC and IR regulations, for every admissible F and α ∈ [0,1]; reason: p. 43 and Example 8
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: measurable regulations → jointly measurable pricing rules and taxes with finite expectations; reason: makes Π, CS and the objective well defined
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 9, p. 42

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_27.hex_24.Def_ScreeningFrontiers_Regulation

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 9** (arXiv:2602.20087v2, Proposition 9, p. 42). If `S(θ,t)` is log-submodular, then uniform pricing regulations are
optimal. If `S(θ,t)` is log-supermodular, then discriminatory pricing regulations are optimal.

Setting (Section 5.5, pp. 41–42): consumer values `θ ∈ [θ̲, θ̄]` with law `G`; monopolist cost type
`t ∈ [t̲, t̄]` with an admissible distribution, independent of `θ`; cost `c(θ,t)` strictly
decreasing in `t`; total surplus `S(θ,t) = θ − c(θ,t)` positive and continuously differentiable;
pricing rules may randomize with `r ∼ U[0,1]`; the regulator maximizes
`E[CS + T] + α E[Π − T]`, `α ∈ [0,1]`, over IC and IR regulations; `G` is any probability distribution on `[θ̲, θ̄]` (Section 5.5
states no further condition on `G`). "Optimal" means some regulation of
the named class is optimal among all IC and IR regulations, for every admissible `F` and every
`α ∈ [0,1]`. Log-modularity of the positive `S` is multiplicative. -/
theorem proposition_9 (tl th θl θh : ℝ) (hθ : θl < θh) (G : Measure ℝ) [IsProbabilityMeasure G]
    (hG : G (Icc θl θh)ᶜ = 0)
    (c : ℝ → ℝ → ℝ) (hcdec : ∀ θ ∈ Icc θl θh, StrictAntiOn (c θ) (Icc tl th))
    (hSpos : ∀ θ ∈ Icc θl θh, ∀ t ∈ Icc tl th, 0 < θ - c θ t)
    (hSC1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.1 - c z.1 z.2) (Icc θl θh ×ˢ Icc tl th)) :
    ((∀ θ ∈ Icc θl θh, ∀ θ' ∈ Icc θl θh, θ < θ' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        (θ - c θ t) * (θ' - c θ' t') ≤ (θ' - c θ' t) * (θ - c θ t')) →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ α ∈ Icc (0 : ℝ) 1,
        ∃ m : RegMech, IsUniformPricing (Icc tl th) m ∧
          RegFeasible (Icc tl th) G c (densityMeasure tl th f) m ∧
          ∀ m' : RegMech, RegFeasible (Icc tl th) G c (densityMeasure tl th f) m' →
            regObjective G c (densityMeasure tl th f) α m' ≤ regObjective G c (densityMeasure tl th f) α m) ∧
    ((∀ θ ∈ Icc θl θh, ∀ θ' ∈ Icc θl θh, θ < θ' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        (θ - c θ t) * (θ' - c θ' t') ≥ (θ' - c θ' t) * (θ - c θ t')) →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ α ∈ Icc (0 : ℝ) 1,
        ∃ m : RegMech, IsDiscriminatoryPricing (Icc tl th) θh m ∧
          RegFeasible (Icc tl th) G c (densityMeasure tl th f) m ∧
          ∀ m' : RegMech, RegFeasible (Icc tl th) G c (densityMeasure tl th f) m' →
            regObjective G c (densityMeasure tl th f) α m' ≤ regObjective G c (densityMeasure tl th f) α m) := by sorry

end ScreeningFrontiers
