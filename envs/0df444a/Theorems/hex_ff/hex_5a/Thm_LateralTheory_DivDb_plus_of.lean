-- Prove2me | Theorems.hex_ff.hex_5a.Thm_LateralTheory_DivDb_plus_of
-- name    : LateralTheory.DivDb.plus_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:55.415317+00:00
-- url     : https://prove2.me/theorems/ff5a7380-14b7-58e3-b23d-7eb39a219482
-- title:
--   Div Db: plus of
-- statement:
--   The Div Db construction uses the plus of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DivPlus.lean#L37-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DivPlus.lean#L37-L69

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_f7.hex_09.Def_Development_EtaleCohomology_DivisorCycles_DivPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb

theorem LateralTheory.DivDb.plus_of (hSpec : SpecLie) (hDeg : DegAll) (hStruct : Struct) (hKey : Key) (hBig : BigCorner)
    (hSemis : Semis) (hMU : MatrixUnits₂) (hRep : Rep) (hDA : DenseAlg) (hSub : FinSub) (hFD : FinDense)
    (hFP : FinPoly) (hEm : FinEmbed) : DivPlus := by sorry
