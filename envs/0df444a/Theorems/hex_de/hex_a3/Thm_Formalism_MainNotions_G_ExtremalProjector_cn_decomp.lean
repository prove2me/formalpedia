-- Prove2me | Theorems.hex_de.hex_a3.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_decomp
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:44.962821+00:00
-- url     : https://prove2.me/theorems/dea3fffe-4623-5f10-9e2e-4cce12015235
-- title:
--   Extremal Projector: cn decomp
-- statement:
--   The Extremal Projector construction uses the cn decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L122-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L122-L145

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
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
variable {α : Type*} [BEq α] [LawfulBEq α]

theorem Formalism.MainNotions.G.ExtremalProjector.cn_decomp (F : α → Prop) (l : List α) :
    (∃ lF lG, l = lF ++ lG ∧ (∀ r ∈ lF, F r) ∧ (∀ r ∈ lG, ¬ F r)) ∨
    (∃ l1 g f lF lG, l = l1 ++ g :: f :: (lF ++ lG) ∧ ¬ F g ∧ F f ∧ (∀ r ∈ lF, F r) ∧ (∀ r ∈ lG, ¬ F r)) := by sorry
