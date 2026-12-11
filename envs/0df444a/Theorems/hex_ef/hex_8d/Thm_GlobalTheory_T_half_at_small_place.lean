-- Prove2me | Theorems.hex_ef.hex_8d.Thm_GlobalTheory_T_half_at_small_place
-- name    : GlobalTheory.T.half_at_small_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:59:58.864936+00:00
-- url     : https://prove2.me/theorems/ef8d72ab-f119-5497-acac-0426e07f7073
-- title:
--   T: half at small place
-- statement:
--   The T construction uses the half at small place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfAtSmallPlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfAtSmallPlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_50.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.half_at_small_place : InRange fun Fm x _ i p j P _ w => SmallAt p j P w → HalfAt (Fm.D x i) (Formalism.EigenvalueLevelCeiling.plc w) := by sorry
