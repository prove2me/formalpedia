-- Prove2me | Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
-- name    : GlobalTheory.StepData.IntM.mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:56:32.862019+00:00
-- url     : https://prove2.me/theorems/e32c3cc4-6d44-4aea-9074-d9c2b8ef89da
-- title:
--   Int M: mul
-- statement:
--   The Int M construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ValuationDetOfMemKO.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ValuationDetOfMemKO.lean#L42-L43

import Mathlib
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.StepData
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k]
variable {l m n : Type*}

theorem GlobalTheory.StepData.IntM.mul [Fintype m] {M : Matrix l m k} {M' : Matrix m n k} (h : IntM M) (h' : IntM M') :
    IntM (M * M') := by sorry
