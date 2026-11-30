-- Prove2me | Theorems.hex_f3.hex_31.Thm_PI_ScRefExists_TH_theta_series_existence
-- name    : PI.ScRefExists.TH.theta_series_existence
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:23:16.417699+00:00
-- url     : https://prove2.me/theorems/f33193a6-49aa-43c5-a227-ec10052dbe2e
-- title:
--   TH: theta series existence
-- statement:
--   The TH construction uses the theta series existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/ThetaSeriesExistence.lean#L55-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/ThetaSeriesExistence.lean#L55-L141

import Mathlib
import Definitions.hex_ab.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_ThetaA
import Definitions.hex_b7.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_ThetaSeriesExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S IsDedekindDomain
open PI PI.ScRefExists PI.ScRefExists.TH
variable (I : Formalism.MainNotions.S.AutInst)

theorem PI.ScRefExists.TH.theta_series_existence : PI.ScRefExists.Sk.ThetaEx := by sorry
