-- Prove2me | Theorems.hex_f0.hex_08.Thm_PI_VolStabS_densVLC_of
-- name    : PI.VolStabS.densVLC_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:57.421129+00:00
-- url     : https://prove2.me/theorems/f008f8d1-a216-50ac-ad3f-0d74317cb4e5
-- title:
--   Vol Stab S: dens VLC of
-- statement:
--   The Vol Stab S construction uses the dens VLC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSt.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSt.lean#L47-L59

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

theorem PI.VolStabS.densVLC_of (hT : TensAll) (hNA : TensNA) (hC : DensVCs) : DensVLC := by sorry
