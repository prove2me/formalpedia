-- Prove2me | Theorems.hex_e1.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_esI
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.epsI_esI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:27:25.850345+00:00
-- url     : https://prove2.me/theorems/e13c485e-ef94-41ec-bec8-2092225fd7e4
-- title:
--   NBk: eps I es I
-- statement:
--   The NBk construction uses the eps I es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L95-L98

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

theorem PI.UnitaryGroupMassFormula.DLm.NBk.epsI_esI (a : Fin r) : epsI k r (esI k r a) = 1 := by sorry
