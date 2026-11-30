-- Prove2me | Theorems.hex_fa.hex_2b.Thm_GlobalTheory_HTW_WordData_Mi_add_hi_le_two_mul
-- name    : GlobalTheory.HTW.WordData.Mi_add_hi_le_two_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:56:24.070595+00:00
-- url     : https://prove2.me/theorems/fa2b05d7-7312-549f-9f68-dc0a32e3126a
-- title:
--   Word Data: Mi add hi le two mul
-- statement:
--   The Word Data construction uses the Mi add hi le two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeight.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeight.lean#L13-L21

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLeParametersPageHeightStatement
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOrStatement
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.WordData.Mi_add_hi_le_two_mul {n : ℕ} (W : WordData n) (hB : W.Box) (hT : W.ThickOr) (i : ZMod n) :
    W.Mi i + W.hi i ≤ 2 * (W.b + W.η + W.S) := by sorry
