-- Prove2me | Theorems.hex_f9.hex_fd.Thm_PI_VolStabSW_RestrProdA_latCofin_holds
-- name    : PI.VolStabSW.RestrProdA.latCofin_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:10:20.257003+00:00
-- url     : https://prove2.me/theorems/f9fd0c65-7897-47a6-83c2-479ecca12fb3
-- title:
--   Restr Prod A: lat Cofin holds
-- statement:
--   The Restr Prod A construction uses the lat Cofin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RestrProdA.lean#L114-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RestrProdA.lean#L114-L134

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_2c.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PosNear
import Definitions.hex_14.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.RestrProdA
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct

theorem PI.VolStabSW.RestrProdA.latCofin_holds : LatCofin := by sorry
