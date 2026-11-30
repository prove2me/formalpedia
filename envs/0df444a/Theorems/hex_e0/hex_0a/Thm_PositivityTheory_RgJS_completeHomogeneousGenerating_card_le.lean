-- Prove2me | Theorems.hex_e0.hex_0a.Thm_PositivityTheory_RgJS_completeHomogeneousGenerating_card_le
-- name    : PositivityTheory.RgJS.completeHomogeneousGenerating.card_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:34:07.917707+00:00
-- url     : https://prove2.me/theorems/e00a89d4-ecd9-5e95-933f-b1965ea338c0
-- title:
--   complete Homogeneous Generating: card le
-- statement:
--   The complete Homogeneous Generating construction uses the card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/HGenerators/CompleteHomogeneousGenerating.lean#L52-L63

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_2e.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_HGenerators_CompleteHomogeneousGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.completeHomogeneousGenerating

theorem PositivityTheory.RgJS.completeHomogeneousGenerating.card_le (m p : ℕ) : ((Finset.Nat.antidiagonalTuple m p).card : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ m := by sorry
