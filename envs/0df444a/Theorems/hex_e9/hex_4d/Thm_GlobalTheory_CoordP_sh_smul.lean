-- Prove2me | Theorems.hex_e9.hex_4d.Thm_GlobalTheory_CoordP_sh_smul
-- name    : GlobalTheory.CoordP.sh_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:26.836376+00:00
-- url     : https://prove2.me/theorems/e94d094a-14f7-53f1-aa02-7a4f8b261247
-- title:
--   Coord P: sh smul
-- statement:
--   The Coord P construction uses the sh smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIdealMulSpanMap.lean#L129-L134

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_da.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIdealMulSpanMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CoordP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CoordP.sh_smul (G : HTGroup p) (z : G.F) (y : G.C) :
    sh G (z • y) = IsCMField.complexConj G.F z • sh G y := by sorry
