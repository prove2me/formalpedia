-- Prove2me | Theorems.hex_e2.hex_0c.Thm_PI_UnitaryGroupMassFormula_QmStar_qmStar_of
-- name    : PI.UnitaryGroupMassFormula.QmStar.qmStar_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:46:19.569599+00:00
-- url     : https://prove2.me/theorems/e20cfbc0-2090-4653-8729-0ccecd3d7f4f
-- title:
--   Qm Star: qm Star of
-- statement:
--   The Qm Star construction uses the qm Star of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegerProductCast/OfFnProdIntCast.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegerProductCast/OfFnProdIntCast.lean#L116-L119

import Definitions.hex_f6.hex_54.Def_Formalism_PeriodIntegrals_QmStar
import Definitions.hex_97.hex_b1.Def_Formalism_PeriodIntegrals_QmRowForm
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_f2.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerProductCast_OfFnProdIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmStar

theorem PI.UnitaryGroupMassFormula.QmStar.qmStar_of (hrow : PI.RowForm) : PI.QmStar := by sorry
