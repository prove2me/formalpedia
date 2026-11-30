-- Prove2me | Theorems.hex_f7.hex_15.Thm_PI_VolStabS_densInf_of_ss
-- name    : PI.VolStabS.densInf_of_ss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:48.848131+00:00
-- url     : https://prove2.me/theorems/f71540d4-4a68-5991-9b39-babbf840edfe
-- title:
--   Vol Stab S: dens Inf of ss
-- statement:
--   The Vol Stab S construction uses the dens Inf of ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfFS.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfFS.lean#L113-L114

import Mathlib
import Definitions.hex_19.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCo
import Definitions.hex_50.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfFS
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Topology
open scoped TensorProduct
open PI.AdicCompletionValuation

theorem PI.VolStabS.densInf_of_ss (h2 : TensR) (h3 : SemisimpleTens) : DensInf := by sorry
