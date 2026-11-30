-- Prove2me | Theorems.hex_ed.hex_c1.Thm_Formalism_ExponentWindows_range_shift
-- name    : Formalism.ExponentWindows.range_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:22:09.322236+00:00
-- url     : https://prove2.me/theorems/edc1710d-acfa-4ab3-b8f6-56594adffdf1
-- title:
--   Exponent Windows: range shift
-- statement:
--   The Exponent Windows construction uses the range shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L163-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L163-L190

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ}

theorem Formalism.ExponentWindows.range_shift (x : ℕ → ℕ) (hmono : StrictMono x) (hx0 : x 0 = 0) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (r q : ℕ) :
    (∃ m, x m = r + q * n) ↔ ∃ m, x m = r := by sorry
