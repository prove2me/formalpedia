-- Prove2me | Theorems.hex_fa.hex_c2.Thm_PI_VolStabS_densV_of
-- name    : PI.VolStabS.densV_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:35:14.48881+00:00
-- url     : https://prove2.me/theorems/fac297fd-77c9-5acc-b767-7eea9b4404ec
-- title:
--   Vol Stab S: dens V of
-- statement:
--   The Vol Stab S construction uses the dens V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSt.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSt.lean#L22-L39

import Mathlib
import Definitions.hex_11.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCos
import Definitions.hex_2b.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSt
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Topology
open scoped TensorProduct

theorem PI.VolStabS.densV_of (hT : TensAll) (hNA : TensNA) (hLC : DensVLC) : DensV := by sorry
