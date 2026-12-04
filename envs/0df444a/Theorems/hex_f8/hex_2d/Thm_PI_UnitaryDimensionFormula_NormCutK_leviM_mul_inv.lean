-- Prove2me | Theorems.hex_f8.hex_2d.Thm_PI_UnitaryDimensionFormula_NormCutK_leviM_mul_inv
-- name    : PI.UnitaryDimensionFormula.NormCutK.leviM_mul_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:08:27.057536+00:00
-- url     : https://prove2.me/theorems/f82dadc6-076a-5fab-82da-1572953ae57e
-- title:
--   Norm Cut K: levi M mul inv
-- statement:
--   The Norm Cut K construction uses the levi M mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IsUnitDetLeviM.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IsUnitDetLeviM.lean#L18-L19

import Mathlib
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)

theorem PI.UnitaryDimensionFormula.NormCutK.leviM_mul_inv {x : X.B.I.Gf} (hx : Good X x) (v : TR.Pl) : leviM TR x v * leviM TR x⁻¹ v = 1 := by sorry
