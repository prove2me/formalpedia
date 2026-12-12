-- Prove2me | Theorems.hex_df.hex_86.Thm_ExPostPrivacy_randomized_response
-- name    : ExPostPrivacy.randomized_response
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:04:58.010078+00:00
-- url     : https://prove2.me/theorems/df8695de-5767-5804-a5f0-692f5f11acd2
-- title:
--   Worked mechanism for the concentrated branch
-- statement:
--   Binary randomized response at logit $t$ has two-sided concentration cost $\rho=t\tanh(t/2)$ and the resulting converted DP bound for any slack $\beta\in(0,1)$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.3, application of ZCDPtoGDP.Sharp.Aux.rr_zcdp

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem randomized_response (t β : ℝ) (hb : 0 < β) (hb' : β < 1) :
    let ρ := t * Real.tanh (t/2)
    let M := fun b : Bool => randResp t b
    PairZ (M true) (M false) ρ ∧
    ContinualCounting.IsApproxDP (fun b b' : Bool => b ≠ b') M (convert ρ β) β := by sorry

end ExPostPrivacy
