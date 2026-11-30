-- Prove2me | Theorems.hex_eb.hex_c9.Thm_OpenProblems_QEDE085_claim
-- name    : OpenProblems.QEDE085.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:10.430241+00:00
-- url     : https://prove2.me/theorems/ebc91f65-fe2c-513a-b1ae-cc5bc43e5e35
-- title:
--   How fast does eps_k vanish for k-OV in low dimension?
-- statement:
--   Prove or disprove: there are absolute constants c > 0 and p ∈ ℕ such that for every k ≥ 2, k-OV on k sets of n vectors in {0,1}^d is solvable by a deterministic word-RAM algorithm in time O_k(2^{(1 - c/ln k) d} · n^p). (The exponent p must not depend on k: otherwise brute force n^k·d makes the statement trivial. Companion SCC direction is separate.)
-- source:
--   QED open problem QED-E085, https://floration.github.io/QED/#QED-E085

import Mathlib
import Definitions.hex_c7.hex_30.Def_QED_E085

namespace OpenProblems.QEDE085
theorem claim : Claim := by sorry
end OpenProblems.QEDE085
