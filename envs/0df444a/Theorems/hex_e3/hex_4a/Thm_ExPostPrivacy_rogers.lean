-- Prove2me | Theorems.hex_e3.hex_4a.Thm_ExPostPrivacy_rogers
-- name    : ExPostPrivacy.rogers
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:09:00.486844+00:00
-- url     : https://prove2.me/theorems/e34a185a-9723-55db-a629-9839fa409cc3
-- title:
--   Rogers et al. Theorem 6 — One budget for both mechanisms
-- statement:
--   For any adaptive request strategy, alternate approximate zCDP with unit-sensitivity Brownian refinement. Reserve worst-case costs, debit realized costs, and stop on refusal. For $\rho>0$, $\delta\ge0$ and $0<\beta<1$, the resulting full transcript is a probability law satisfying $(\rho+2\sqrt{2\rho\log(1/\beta)},\delta+\beta)$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Equation (4) and Theorem 6

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem rogers {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (u d : Rate R Y) (ρ δ : ℝ) (hr : 0 < ρ) (hd : 0 ≤ δ)
    (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → Joint P x x' c u d ρ δ) :
    let M := output P A (shared c u d ρ δ)
    (∀ x, IsProbabilityMeasure (M x)) ∧
    ContinualCounting.IsApproxDP adj M (ρ + 2 * Real.sqrt (2 * ρ * Real.log (1/β))) (δ + β) := by sorry

end ExPostPrivacy
