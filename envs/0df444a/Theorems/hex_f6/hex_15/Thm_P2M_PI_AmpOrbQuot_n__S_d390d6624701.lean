-- Prove2me | Theorems.hex_f6.hex_15.Thm_P2M_PI_AmpOrbQuot_n__S_d390d6624701
-- name    : P2M_PI_AmpOrbQuot_n__S_d390d6624701
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:26.607729+00:00
-- url     : https://prove2.me/theorems/f615f0c9-e73f-5ebb-944b-12d9873ebf5a
-- title:
--   P2 M PI Amp Orb Quot n  S d390d6624701: P2 M PI Amp Orb Quot n  S d390d6624701
-- statement:
--   The P2 M PI Amp Orb Quot n  S d390d6624701 construction uses the P2 M PI Amp Orb Quot n  S d390d6624701 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L20-L22

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem P2M_PI_AmpOrbQuot_n__S_d390d6624701 {i : Fin (2 * r + k + 1)} (h : r + k < i.val) : nβ k r i = r + 1 := by sorry

alias «PI».«AmpOrbQuot».«nβ_S» := P2M_PI_AmpOrbQuot_n__S_d390d6624701
