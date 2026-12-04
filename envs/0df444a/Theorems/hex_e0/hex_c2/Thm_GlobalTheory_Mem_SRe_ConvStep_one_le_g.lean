-- Prove2me | Theorems.hex_e0.hex_c2.Thm_GlobalTheory_Mem_SRe_ConvStep_one_le_g
-- name    : GlobalTheory.Mem.SRe.ConvStep.one_le_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:19:44.193486+00:00
-- url     : https://prove2.me/theorems/e0c25d5e-fd1c-5f78-a3a6-58566c7bc8d1
-- title:
--   Conv Step: one le g
-- statement:
--   The Conv Step construction uses the one le g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EvalConvGroupAlg.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EvalConvGroupAlg.lean#L58-L60

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalActIntertwines
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EvalConvGroupAlg
import Theorems.hex_90.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_one_le_g

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.ConvStep
variable {D : D7}

theorem GlobalTheory.Mem.SRe.ConvStep.one_le_g (X : HidaSetting D) : 1 ≤ X.B.g := by sorry
