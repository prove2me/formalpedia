-- Prove2me | Theorems.hex_f6.hex_46.Thm_NearlyOptimalListLabeling_full_array_of_half_array
-- name    : NearlyOptimalListLabeling.full_array_of_half_array
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T09:15:45.729753+00:00
-- url     : https://prove2.me/theorems/f646a01e-78d4-57f2-8d1f-80bc9e3a0d38
-- title:
--   Full array bound from half-array bound by phases
-- statement:
--   If half-full arrays admit expected amortized relabeling cost $O(\log n(\log\log n)^3)$ per insertion, then a completely full array of size $n$ filled by $n$ insertions from empty admits $O(\log^2 n(\log\log n)^3)$ per insertion, via the phase reduction: the array is filled in $O(\log n)$ phases in which the free fraction halves, each phase rebuilt with a half-array algorithm on the remaining slack at an extra factor $O(\log n)$.
-- source:
--   child lemma of NearlyOptimalListLabeling.corollary4

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
open NearlyOptimalListLabeling

theorem NearlyOptimalListLabeling.full_array_of_half_array
    (h : ∃ C : ℝ, 0 < C ∧ HalfArrayBound (fun n => C * seeSawRate n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, BatchBound n 0 n (C * fullRate n) := by sorry
