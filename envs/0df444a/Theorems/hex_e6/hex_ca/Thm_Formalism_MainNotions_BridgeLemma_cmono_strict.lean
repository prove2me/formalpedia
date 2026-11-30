-- Prove2me | Theorems.hex_e6.hex_ca.Thm_Formalism_MainNotions_BridgeLemma_cmono_strict
-- name    : Formalism.MainNotions.BridgeLemma.cmono_strict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:36.874164+00:00
-- url     : https://prove2.me/theorems/e6ca2785-d5f7-4b8f-8ec9-4dab83b1089d
-- title:
--   Bridge Lemma: cmono strict
-- statement:
--   The Bridge Lemma construction uses the cmono strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellMono.lean#L15-L20

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_79.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellMono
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

theorem Formalism.MainNotions.BridgeLemma.cmono_strict (p q : Fin n) (y : K) (h : p < q) : StrictUp (cmonoE p q y) := by sorry
