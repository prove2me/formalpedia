-- Prove2me | Theorems.hex_ec.hex_44.Thm_PI_VolStabS_InvariantStabilizerAssembly_invStab_of_finVol
-- name    : PI.VolStabS.InvariantStabilizerAssembly.invStab_of_finVol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:50.194618+00:00
-- url     : https://prove2.me/theorems/ec447407-42ce-5a74-8662-bd74935f1ac6
-- title:
--   Invariant Stabilizer Assembly: inv Stab of fin Vol
-- statement:
--   The Invariant Stabilizer Assembly construction uses the inv Stab of fin Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/InvariantStabilizerAssembly.lean#L43-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/InvariantStabilizerAssembly.lean#L43-L65

import Mathlib
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
import Definitions.hex_c5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStabFin
import Definitions.hex_8e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvariantStabilizerAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.InvariantStabilizerAssembly
open PI.VolStabS MeasureTheory Measure Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField PI.VolFromSW
open scoped TensorProduct

theorem PI.VolStabS.InvariantStabilizerAssembly.invStab_of_finVol (hFV : FinVolStab) : InvStab := by sorry
