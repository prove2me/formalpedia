-- Prove2me | Theorems.hex_e7.hex_45.Thm_DualFramesAlt_Val_not_dvd_of_dvd_sub_one
-- name    : DualFramesAlt.Val.not_dvd_of_dvd_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:31.967611+00:00
-- url     : https://prove2.me/theorems/e7457446-2e83-4d8f-a67a-ee6a4887c675
-- title:
--   Val: not dvd of dvd sub one
-- statement:
--   The Val construction uses the not dvd of dvd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SumIocPadicValNatAddFactorial.lean#L42-L45

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]

theorem DualFramesAlt.Val.not_dvd_of_dvd_sub_one {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : ¬ (p : ℤ_[p]) ∣ u := by sorry
