-- Prove2me | Theorems.hex_ea.hex_f8.Thm_UpperTheory_N_Num_lam_le
-- name    : UpperTheory.N.Num.lam_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:46.280906+00:00
-- url     : https://prove2.me/theorems/eaf84044-65a0-48cc-9c0d-6a87a37c034e
-- title:
--   Num: lam le
-- statement:
--   The Num construction uses the lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumBounds.lean#L46-L59

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l s : ℕ} {h : ℝ}

theorem UpperTheory.N.Num.lam_le (hl : 2 ≤ l) (hs : 1 ≤ s) (hh : 1 ≤ h) : lam l s h ≤ 6 * h * s := by sorry
