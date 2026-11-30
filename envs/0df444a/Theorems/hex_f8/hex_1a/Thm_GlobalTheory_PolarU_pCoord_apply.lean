-- Prove2me | Theorems.hex_f8.hex_1a.Thm_GlobalTheory_PolarU_pCoord_apply
-- name    : GlobalTheory.PolarU.pCoord_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:10.514229+00:00
-- url     : https://prove2.me/theorems/f81a91ef-6625-5901-9313-2836c349c006
-- title:
--   Polar U: p Coord apply
-- statement:
--   The Polar U construction uses the p Coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetSinhcAdjointUpperRightCoordEqPolJ.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetSinhcAdjointUpperRightCoordEqPolJ.lean#L16-L17

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_7d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetComplexification
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory

theorem GlobalTheory.PolarU.pCoord_apply {p q : ℕ} (C : Fin p → Fin q → ℂ) (ab : PIx p q) :
    pCoord p q C ab = pY C ab.1.1 ab.1.2 := by sorry
