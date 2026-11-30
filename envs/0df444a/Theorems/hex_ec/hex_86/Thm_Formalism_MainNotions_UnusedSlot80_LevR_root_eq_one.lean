-- Prove2me | Theorems.hex_ec.hex_86.Thm_Formalism_MainNotions_UnusedSlot80_LevR_root_eq_one
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.root_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:01.264271+00:00
-- url     : https://prove2.me/theorems/ec866170-a72d-59c8-b55b-86e73612a81c
-- title:
--   Lev R: root eq one
-- statement:
--   The Lev R construction uses the root eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L656-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L656-L686

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.LevR.root_eq_one {l : ℕ} [Fact l.Prime] (t : ℚ_[l]) (ht : t ^ (l - 1) = 1) (h1 : ‖t - 1‖ < 1) :
    t = 1 := by sorry
