-- Prove2me | Theorems.hex_fa.hex_a8.Thm_Sublemma_MO_mo_96334
-- name    : Sublemma.MO.mo_96334
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:09.56014+00:00
-- url     : https://prove2.me/theorems/faa80683-aad9-56ab-8a91-8bb5d5b0deeb
-- title:
--   Counting Egyptian fractions with bounded denominators (OEIS A020473)
-- statement:
--   # Counting Egyptian fractions with bounded denominators (OEIS A020473)
--
--   The question asks how to compute the terms of OEIS A020473, the number of ways
--   of writing `1` as a sum of reciprocals of positive integers that are at most `n`
--   (repetitions allowed, order irrelevant). A representation is the multiplicity
--   vector `b` with `b k` copies of `1/(k+1)` for `k < n`, and `∑ b k / (k+1) = 1`.
--   Since each term is at most `1`, `b k ≤ k + 1` is automatic, so the search space is
--   the box `b k ∈ {0, ..., k+1}`.
--
--   Only the explicit finite special case n = 1, ..., 6 is formalized: the values
--   `1, 2, 3, 5, 6, 13` listed in the OEIS entry.
--
--   Source: https://mathoverflow.net/questions/96334
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/96334

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Sublemma_Rem_mo_96334

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_96334 : (List.range 6).map (fun i => egyptCount (i + 1)) = [1, 2, 3, 5, 6, 13] := by sorry
end Sublemma.MO
