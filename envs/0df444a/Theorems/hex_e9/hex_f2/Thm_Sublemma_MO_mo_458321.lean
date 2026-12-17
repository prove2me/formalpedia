-- Prove2me | Theorems.hex_e9.hex_f2.Thm_Sublemma_MO_mo_458321
-- name    : Sublemma.MO.mo_458321
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:49.834484+00:00
-- url     : https://prove2.me/theorems/e9f2c13c-83bf-508c-b1bc-9412890bdb85
-- title:
--   One binary-search query for the two-coordinate case
-- statement:
--   # One binary-search query for the two-coordinate case
--   The question describes recovering coordinates using shifted argmax queries.
--   For x₂ = 1, comparing x₁ with the midpoint of an interval is a query with
--   shifts 0 and midpoint-1. Whichever coordinate wins, the corresponding new
--   interval still contains x₁ and has half the old length. Equality is assigned
--   to the first coordinate, as in the question.
--
--   Source: https://mathoverflow.net/questions/458321
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/458321

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_458321 : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi →
    ((1 + ((lo+hi)/2-1) ≤ x) →
      (lo+hi)/2 ≤ x ∧ x ≤ hi ∧ hi-(lo+hi)/2 = (hi-lo)/2) ∧
    (¬ (1 + ((lo+hi)/2-1) ≤ x) →
      lo ≤ x ∧ x ≤ (lo+hi)/2 ∧ (lo+hi)/2-lo = (hi-lo)/2) := by sorry
end Sublemma.MO
