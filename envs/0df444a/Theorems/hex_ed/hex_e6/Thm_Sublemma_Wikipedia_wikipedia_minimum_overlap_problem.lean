-- Prove2me | Theorems.hex_ed.hex_e6.Thm_Sublemma_Wikipedia_wikipedia_minimum_overlap_problem
-- name    : Sublemma.Wikipedia.wikipedia_minimum_overlap_problem
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:06:55.971591+00:00
-- url     : https://prove2.me/theorems/ede6ef34-ea81-52cf-a7fe-87e963b3fc05
-- title:
--   Minimum overlap for two sets of size four
-- statement:
--   # Minimum overlap for two sets of size four
--
--   Source: https://en.wikipedia.org/wiki/Minimum_overlap_problem
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We verify the exact minimum overlap M(4). The interval is translated
--   to {0, ..., 7}, which preserves differences. The 15 possible
--   differences are indexed by adding 7.
-- source:
--   https://en.wikipedia.org/wiki/Minimum_overlap_problem

import Mathlib
import Definitions.hex_9a.hex_32.Def_Sublemma_Rem_wikipedia_minimum_overlap_problem

set_option autoImplicit false

open Problem

namespace Sublemma.Wikipedia
theorem wikipedia_minimum_overlap_problem :
    (∃ A ∈ halves, ∀ k : Fin 15, overlap A k ≤ 2) ∧
    (∀ A ∈ halves, ∃ k : Fin 15, 2 ≤ overlap A k) := by sorry
end Sublemma.Wikipedia
