-- Prove2me | Theorems.hex_fd.hex_ca.Thm_Formalism_MainNotions_WachCoordinates_Br_Hmax_sh
-- name    : Formalism.MainNotions.WachCoordinates.Br.Hmax_sh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:49:47.682671+00:00
-- url     : https://prove2.me/theorems/fdcad283-2771-5ca2-95e6-26e45e727cb0
-- title:
--   Br: Hmax sh
-- statement:
--   The Br construction uses the Hmax sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L75-L81

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)
variable [NeZero n]

theorem Formalism.MainNotions.WachCoordinates.Br.Hmax_sh (H : ZMod n → ℕ) : Hmax n (sh a H) = Hmax n H := by sorry
