-- Prove2me | Theorems.hex_e8.hex_ab.Thm_CardinCollinsNagatsu2026_matching_singletons
-- name    : CardinCollinsNagatsu2026.matching_singletons
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:43.065227+00:00
-- url     : https://prove2.me/theorems/e8ab27f8-a30e-5ced-a6b4-71c03d943764
-- title:
--   Centered singletons on a matching
-- statement:
--   If S is a matching, E prod_{e in S} [s_e] = sum_j C(|S|,j) (-1/N)^{|S|-j} / (N)_j.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, singleton binomial formula (label eq:singleton-binomial)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem matching_singletons {N : ℕ} (S : Finset (Fin N × Fin N)) (hS : IsMatching S) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) *
        (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ) := by sorry

end CardinCollinsNagatsu2026
