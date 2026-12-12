-- Prove2me | Theorems.hex_fc.hex_00.Thm_ExPostPrivacy_theorem_2
-- name    : ExPostPrivacy.theorem_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:05:59.823453+00:00
-- url     : https://prove2.me/theorems/fc007206-32be-5600-b03f-199901b4739e
-- title:
--   Theorem 2 — Fully adaptive concentrated privacy filter
-- statement:
--   Admit while $R+2\sqrt{R\log(1/\beta)}\le\varepsilon$ and $D\le\delta$, using the proposed cumulative concentration and exceptional weight $R,D$. The stopped transcript satisfies $(\varepsilon,\delta+\beta)$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 2, p. 6

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem theorem_2 {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (r d : Rate R Y)
    (ε δ β : ℝ) (he : 0 < ε) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w,
      allowed (zGate r d ε δ β) n w →
        let h := context n w
        let M := (P.rule n h).law
        let L := (H.rule n h).law
        Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h)) :
    ContinualCounting.IsApproxDP adj (output P A (zGate r d ε δ β)) ε (δ + β) := by sorry

end ExPostPrivacy
