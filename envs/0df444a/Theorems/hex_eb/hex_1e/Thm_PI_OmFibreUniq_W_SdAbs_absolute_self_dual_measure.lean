-- Prove2me | Theorems.hex_eb.hex_1e.Thm_PI_OmFibreUniq_W_SdAbs_absolute_self_dual_measure
-- name    : PI.OmFibreUniq.W.SdAbs.absolute_self_dual_measure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:53:32.47195+00:00
-- url     : https://prove2.me/theorems/eb1e3a83-ef1a-5e17-a52c-b0d81e02a63b
-- title:
--   Sd Abs: absolute self dual measure
-- statement:
--   The Sd Abs construction uses the absolute self dual measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HaarFibreUniqueness/SdExAbs.lean#L414-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HaarFibreUniqueness/SdExAbs.lean#L414-L416

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_a9.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExCore
import Definitions.hex_90.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExChar
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.SdAbs
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Topology Filter NumberField IsDedekindDomain
open PI.VolStabSW.SdUniqW PI.OmFibreUniq.W.SdCore PI.OmFibreUniq.W.SdChar
open scoped ENNReal

theorem PI.OmFibreUniq.W.SdAbs.absolute_self_dual_measure : PI.OmFibreUniq.W.Sd.AbsSd := by sorry
