-- Prove2me | Theorems.hex_f4.hex_b6.Thm_GaspariniIacopetta2026_corollary_2
-- name    : GaspariniIacopetta2026.corollary_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:59.003712+00:00
-- url     : https://prove2.me/theorems/f4b68ed0-c52d-5b7e-b704-88c8f4449e03
-- title:
--   Corollary 2: largest conditional error (eta - max(q - q~, 0))/q~
-- statement:
--   With a unique correct conclusion of ideal probability q and an actual attempt that may return a wrong conclusion, attempt error at most eta < q and success probability q~ in [q - eta, min(1, q + eta)], the largest conditional probability of a wrong conclusion is (eta - max(q - q~, 0))/q~.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Corollary 2

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem corollary_2 (q η qt : ℝ) (hη : 0 ≤ η) (hηq : η < q) (hlo : q - η ≤ qt)
    (hhi : qt ≤ min 1 (q + η)) :
    IsGreatest {e : ℝ | ∃ w : ℝ, 0 ≤ w ∧ w ≤ qt ∧
        tv ![q, 0, 1 - q] ![qt - w, w, 1 - qt] ≤ η ∧ e = w / qt}
      ((η - max (q - qt) 0) / qt) := by
  sorry

end GaspariniIacopetta2026
