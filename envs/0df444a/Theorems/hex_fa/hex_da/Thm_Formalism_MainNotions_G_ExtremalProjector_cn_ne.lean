-- Prove2me | Theorems.hex_fa.hex_da.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_ne
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:47.522705+00:00
-- url     : https://prove2.me/theorems/fada3ceb-8ad9-49b7-844c-3d0b3dc0b538
-- title:
--   Extremal Projector: cn ne
-- statement:
--   The Extremal Projector construction uses the cn ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L22-L25

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.cn_ne {x1 x2 y1 y2 : Fin n} (h : ¬ (x1.val = y1.val ∧ x2.val = y2.val)) : (x1, x2) ≠ (y1, y2) := by sorry
