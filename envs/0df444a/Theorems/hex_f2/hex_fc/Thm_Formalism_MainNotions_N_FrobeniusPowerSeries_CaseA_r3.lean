-- Prove2me | Theorems.hex_f2.hex_fc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_CaseA_r3
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.r3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:27.110289+00:00
-- url     : https://prove2.me/theorems/f2fcc4b0-ac14-532d-877f-01d8c48cbae6
-- title:
--   Case A: r3
-- statement:
--   The Case A construction uses the r3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbNn.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LogbNn.lean#L33-L44

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.CaseA.r3 {x H : ℝ} (hx : 11 ≤ x) (hH : 0 ≤ H) :
    H * (2 * x - 1) / (x - 1) ^ 2 * (x - 1)⁻¹ ≤ 77 / 30 * H * x⁻¹ ^ 2 := by sorry
