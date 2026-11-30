-- Prove2me | Theorems.hex_f1.hex_d8.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_sw
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_sw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:59:22.508741+00:00
-- url     : https://prove2.me/theorems/f1d8f966-4f1f-48d9-a528-461f67cece04
-- title:
--   NBk: Hpk sw
-- statement:
--   The NBk construction uses the Hpk sw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L164-L165

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_sw (a : Fin r) (j : Fin (k + 1)) : Hpk k r (esI k r a) (wI k r j) = 0 := by sorry
