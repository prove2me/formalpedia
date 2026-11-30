-- Prove2me | Theorems.hex_ff.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_abs_min_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_abs_min_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:38.417599+00:00
-- url     : https://prove2.me/theorems/ff197576-f7b9-5f7d-9931-e05984a606d1
-- title:
--   Pf: nc abs min le
-- statement:
--   The Pf construction uses the nc abs min le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L34-L38

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_d3.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSummableMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_abs_min_le (a b : ℝ) (hb : 0 ≤ b) : |min a b| ≤ |a| := by sorry
