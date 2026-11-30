-- Prove2me | Theorems.hex_e7.hex_09.Thm_Formalism_MainNotions_flipOneThree_Pf_div_small
-- name    : Formalism.MainNotions.flipOneThree.Pf.div_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:10.249632+00:00
-- url     : https://prove2.me/theorems/e7097aef-db4f-5e76-9b5a-1e788278fd70
-- title:
--   Pf: div small
-- statement:
--   The Pf construction uses the div small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdDensityFacts.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdDensityFacts.lean#L11-L13

import Definitions.hex_fd.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensAbs
import Definitions.hex_17.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdDensityFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.div_small (x w Yb c : ℝ) (hw : 0 < w) (hYb : 400 ≤ Yb) (h : x * Yb ≤ c * w) : x / w ≤ c / Yb := by sorry
