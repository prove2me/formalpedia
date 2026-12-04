-- Prove2me | Theorems.hex_dd.hex_fb.Thm_Formalism_IndefR_AutomorphicEvaluation_fund_image_of
-- name    : Formalism.IndefR.AutomorphicEvaluation.fund_image_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:56:56.475075+00:00
-- url     : https://prove2.me/theorems/ddfbaae1-05b3-5073-b10f-f59c34dcae16
-- title:
--   Automorphic Evaluation: fund image of
-- statement:
--   The Automorphic Evaluation construction uses the fund image of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L100-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L100-L155

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.L2.SG.RowDict
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.AutomorphicEvaluation.fund_image_of (μ : Measure (GA D (D.sp.Y 0)))
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (c : ℝ)
    (hι : Measurable ι) (hιs : Measurable ι.symm) (hc : 0 < c)
    (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ)
    (hH : μ.IsHaarMeasure)
    (hrat : ∀ g, g ∈ GQ (D.sp.Y 0) ↔ ι g ∈ X.B.I.GFset) :
    IsFundamentalDomain (GQ (D.sp.Y 0)) (ι.symm '' X.B.fund) μ := by sorry
