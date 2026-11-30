-- Prove2me | Theorems.hex_df.hex_8d.Thm_Formalism_MainNotions_GramProductBounds_one_le_sizeZ
-- name    : Formalism.MainNotions.GramProductBounds.one_le_sizeZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:26.640188+00:00
-- url     : https://prove2.me/theorems/df8d970c-6778-49e4-8878-94ba8acab317
-- title:
--   Gram Product Bounds: one le size Z
-- statement:
--   The Gram Product Bounds construction uses the one le size Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBound.lean#L32-L35

import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Definitions.hex_37.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.GramProductBounds.one_le_sizeZ (b C : ℝ) (Z : GramM D) : 1 ≤ Cnt.sizeZ D b C Z := by sorry
