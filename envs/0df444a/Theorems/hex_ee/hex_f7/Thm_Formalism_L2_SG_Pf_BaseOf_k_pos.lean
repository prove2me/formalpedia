-- Prove2me | Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_BaseOf_k_pos
-- name    : Formalism.L2.SG.Pf.BaseOf.k_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:19.029541+00:00
-- url     : https://prove2.me/theorems/eef741bd-10d5-57c3-9d31-66a259c8a756
-- title:
--   Base Of: k pos
-- statement:
--   The Base Of construction uses the k pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BaseOfCore.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BaseOfCore.lean#L244-L246

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BaseOf
variable {k r : ℕ}
open Formalism.BasicNotions

theorem Formalism.L2.SG.Pf.BaseOf.k_pos (D : D7) : 1 ≤ D.R.k := by sorry
