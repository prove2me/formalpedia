-- Prove2me | Theorems.hex_fe.hex_9f.Thm_Formalism_MainNotions_BridgeLemma_schExt_up
-- name    : Formalism.MainNotions.BridgeLemma.schExt_up
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:27.710513+00:00
-- url     : https://prove2.me/theorems/fe9f14ed-d4a7-4e87-a8fd-9a850b17d67c
-- title:
--   Bridge Lemma: sch Ext up
-- statement:
--   The Bridge Lemma construction uses the sch Ext up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L49-L57

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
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
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem Formalism.MainNotions.BridgeLemma.schExt_up (U : Matrix (Fin n) (Fin n) K) (hU : IsUpUni U) (u : Fin n → K) : IsUpUni (schExt U u 0 1) := by sorry
