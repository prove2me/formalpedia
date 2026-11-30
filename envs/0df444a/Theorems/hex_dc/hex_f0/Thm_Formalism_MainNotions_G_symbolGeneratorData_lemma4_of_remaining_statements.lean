-- Prove2me | Theorems.hex_dc.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_lemma4_of_remaining_statements
-- name    : Formalism.MainNotions.G.symbolGeneratorData.lemma4_of_remaining_statements
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:12.526526+00:00
-- url     : https://prove2.me/theorems/dcf0f67b-2d2d-5c16-a3ab-ba409ac74bc2
-- title:
--   symbol Generator Data: lemma4 of remaining statements
-- statement:
--   The symbol Generator Data construction uses the lemma4 of remaining statements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L51-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L51-L100

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.lemma4_of_remaining_statements (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (hModel : RestModel) (hDiv : RestDivM CLa CD Csz)
    (hW1 : GeneratorSpanInclusion) (hW2 : GeneratorImageIsSymbol) (hMon : RestMon) (hPh : RestPh) : Conclusion6 D CLa CD Csz := by sorry
