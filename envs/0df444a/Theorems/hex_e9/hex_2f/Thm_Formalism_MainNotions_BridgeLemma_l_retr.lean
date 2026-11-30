-- Prove2me | Theorems.hex_e9.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_l_retr
-- name    : Formalism.MainNotions.BridgeLemma.l_retr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:11.557933+00:00
-- url     : https://prove2.me/theorems/e92f6e73-e177-5a0e-91e9-f2e0c5dbf62b
-- title:
--   Bridge Lemma: l retr
-- statement:
--   The Bridge Lemma construction uses the l retr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LretrCancel.lean#L60-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LretrCancel.lean#L60-L116

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_5c.hex_ba.Def_Lemmata_GeneralBFactRightAltForm_Imports
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module

theorem Formalism.MainNotions.BridgeLemma.l_retr : IntegralRetraction := by sorry
