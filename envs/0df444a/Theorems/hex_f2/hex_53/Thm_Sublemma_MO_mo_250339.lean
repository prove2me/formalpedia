-- Prove2me | Theorems.hex_f2.hex_53.Thm_Sublemma_MO_mo_250339
-- name    : Sublemma.MO.mo_250339
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:28.667605+00:00
-- url     : https://prove2.me/theorems/f253384b-ebae-50f5-882d-b92d973fae88
-- title:
--   Closed form of a series with doubly exponential decay
-- statement:
--   # Closed form of a series with doubly exponential decay
--   For real a, b > 1 let s_i = a^i * (1/b)^(2^i). The question asks for a closed form of the
--   sum of s_i over i >= 0 (and a tight upper bound otherwise). This formalizes only the
--   convergence claim that the question presupposes: for all real a, b > 1 the series is summable.
--   No closed form or bound is formalized.
--
--   Source: https://mathoverflow.net/questions/250339
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/250339

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_250339 : ∀ a b : ℝ, 1 < a → 1 < b →
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by sorry
end Sublemma.MO
