-- Prove2me | Theorems.hex_fb.hex_6d.Thm_PI_VolStabS_submLocal_of
-- name    : PI.VolStabS.submLocal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:04:46.09954+00:00
-- url     : https://prove2.me/theorems/fb6d7fa2-aea5-5d7a-a8e3-7c4ae760163c
-- title:
--   Vol Stab S: subm Local of
-- statement:
--   The Vol Stab S construction uses the subm Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfLoc.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfLoc.lean#L25-L34

import Mathlib
import Definitions.hex_d4.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSt
import Definitions.hex_a6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Topology

theorem PI.VolStabS.submLocal_of (h1 : LinDens) (h2 : ChangeVar) : SubmLocal := by sorry
