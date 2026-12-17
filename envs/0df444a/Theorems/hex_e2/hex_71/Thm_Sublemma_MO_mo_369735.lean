-- Prove2me | Theorems.hex_e2.hex_71.Thm_Sublemma_MO_mo_369735
-- name    : Sublemma.MO.mo_369735
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:50.669328+00:00
-- url     : https://prove2.me/theorems/e2719a77-7aab-5be4-b51f-25196162df53
-- title:
--   Sublemma.MO.mo_369735
-- statement:
--   Sublemma.MO.mo_369735
-- source:
--   https://mathoverflow.net/questions/369735

import Mathlib
import Definitions.hex_be.hex_83.Def_Sublemma_Rem_mo_369735

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_369735 :
    (∀ n : ℕ, alg n = Nat.sqrt n) ∧
    (∀ (n d : ℕ),
      Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d)) := by sorry
end Sublemma.MO
