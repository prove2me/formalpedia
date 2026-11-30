-- Prove2me | Theorems.hex_e6.hex_ca.Thm_OpenProblems_QEDM029_claim
-- name    : OpenProblems.QEDM029.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:05:45.435304+00:00
-- url     : https://prove2.me/theorems/e6caa196-1607-4bc1-a737-f793cdd27c4b
-- title:
--   A uniformly samplable counterexample to the poly-time low-degree conjecture
-- statement:
--   For some fixed r >= 3, give a single randomized algorithm that, given 1^n, samples in expected poly(n) time from a permutation-invariant distribution P_n on n-vertex graphs whose low-degree advantage over G(n,1/2) tends to 0 at degree D_n = ceil(c0 (log n)^{r-1}) (some c0 > 0), while after independent edge resampling at a fixed rate delta in (0,1) a deterministic poly-time test distinguishes it from G(n,1/2) with both error probabilities -> 0. (Sufficient route via Mao's construction: find in poly(n) time evaluation points with every <= L of the vectors phi(x_i) linearly independent.)
-- source:
--   QED open problem QED-M029, https://floration.github.io/QED/#QED-M029

import Mathlib
import Definitions.hex_19.hex_41.Def_QED_M029

namespace OpenProblems.QEDM029
theorem claim : Claim := by sorry
end OpenProblems.QEDM029
