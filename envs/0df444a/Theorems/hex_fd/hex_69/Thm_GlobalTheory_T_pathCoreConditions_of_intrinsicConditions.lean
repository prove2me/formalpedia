-- Prove2me | Theorems.hex_fd.hex_69.Thm_GlobalTheory_T_pathCoreConditions_of_intrinsicConditions
-- name    : GlobalTheory.T.pathCoreConditions_of_intrinsicConditions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:14:30.22286+00:00
-- url     : https://prove2.me/theorems/fd69771d-3d32-5085-93a2-0bd0cf6190e4
-- title:
--   T: path Core Conditions of intrinsic Conditions
-- statement:
--   The T construction uses the path Core Conditions of intrinsic Conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PathCoreConditionsOfParametersFreeConditionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PathCoreConditionsOfParametersFreeConditionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfSizeFreeConditions
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PathCoreConditionsOfParametersFreeConditionsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pathCoreConditions_of_intrinsicConditions : ∀ (D : D7) (O : GlobalTheory.EX.OB.Obj D) (c : ℝ) (b : BdPt D O c), TiesB D O c b → FieldSmall D O.L → CoreTies O.L O.ex.errX b.T b.R.toRealDat ∧ b.T.pb = b.R.C.P.pb ∧ GlobalTheory.GLq.ESerTie D ∧ b.LevelTie ∧ b.DataTie := by sorry
