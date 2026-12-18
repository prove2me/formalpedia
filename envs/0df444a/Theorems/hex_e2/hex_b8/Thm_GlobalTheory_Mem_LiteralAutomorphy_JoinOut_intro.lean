-- Prove2me | Theorems.hex_e2.hex_b8.Thm_GlobalTheory_Mem_LiteralAutomorphy_JoinOut_intro
-- name    : GlobalTheory.Mem.LiteralAutomorphy.JoinOut.intro
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:37:22.749004+00:00
-- url     : https://prove2.me/theorems/e2b88d12-ff51-5bf6-8712-adc229bdced3
-- title:
--   Join Out: intro
-- statement:
--   The Join Out construction uses the intro property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HypothesisBundleConversions.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HypothesisBundleConversions.lean#L16-L19

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_f3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodStatementOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy

theorem GlobalTheory.Mem.LiteralAutomorphy.JoinOut.intro (h₁ : GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ToricDenominator) (h₂ : GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.Transport)
    (h₃ : GlobalTheory.ToricTransport.TwistedTransport) (h₄ : GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals.ZetaDenominators) (h₅ : GlobalTheory.SqTop.Refl) :
    JoinOut := by sorry
