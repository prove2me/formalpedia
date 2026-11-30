-- Prove2me | Theorems.hex_fe.hex_8e.Thm_Formalism_MainNotions_log_minkM_fN
-- name    : Formalism.MainNotions.log_minkM_fN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:52.570805+00:00
-- url     : https://prove2.me/theorems/fe8e514a-ccfd-58ac-9cfa-ebdfd6184648
-- title:
--   Main Notions: log mink M f N
-- statement:
--   The Main Notions construction uses the log mink M f N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L28-L44

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.log_minkM_fN (R : Ranks) :
    Real.log (minkM (2 * R.f * R.N R.m) : ℝ) ≤ 12 * R.f * R.N R.m * Real.log ((R.f : ℝ) * R.N R.m) := by sorry
