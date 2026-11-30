-- Prove2me | Theorems.hex_f0.hex_18.Thm_MassDataMassesW_NRatW_sigA_inclE
-- name    : MassDataMassesW.NRatW.sigA_inclE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:21.7708+00:00
-- url     : https://prove2.me/theorems/f0181579-b61c-50c4-bfad-9831ecb61a37
-- title:
--   NRat W: sig A incl E
-- statement:
--   The NRat W construction uses the sig A incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean#L86-L89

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

theorem MassDataMassesW.NRatW.sigA_inclE (x : X.B.I.E) :
    Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F) (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) x) =
      Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) (X.B.I.cm.sig x) := by sorry
