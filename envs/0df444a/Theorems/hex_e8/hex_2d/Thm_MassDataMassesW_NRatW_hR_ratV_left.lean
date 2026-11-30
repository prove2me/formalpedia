-- Prove2me | Theorems.hex_e8.hex_2d.Thm_MassDataMassesW_NRatW_hR_ratV_left
-- name    : MassDataMassesW.NRatW.hR_ratV_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:25.683245+00:00
-- url     : https://prove2.me/theorems/e82df969-ec0b-5c3b-bfff-2102f86f393a
-- title:
--   NRat W: h R rat V left
-- statement:
--   The NRat W construction uses the h R rat V left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L73-L78

import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D)

theorem MassDataMassesW.NRatW.hR_ratV_left (x : Fin X.B.I.n → X.B.I.E) (y : Fin X.B.I.n → AF X.B.I.F ⊗[X.B.I.F] X.B.I.E) :
    hR (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (ratV (F := X.B.I.F) (AF X.B.I.F) x) y =
      ∑ j, inclR (AF X.B.I.F) (∑ i, star (x i) * X.B.I.J i j) * y j := by sorry
