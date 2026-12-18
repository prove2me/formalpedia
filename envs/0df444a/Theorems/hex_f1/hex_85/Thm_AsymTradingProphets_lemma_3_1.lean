-- Prove2me | Theorems.hex_f1.hex_85.Thm_AsymTradingProphets_lemma_3_1
-- name    : AsymTradingProphets.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:03.385893+00:00
-- url     : https://prove2.me/theorems/f1850faf-4415-52d2-baef-0bcf40742e94
-- title:
--   Lemma 3.1 — LPIID is a relaxation: LP(y*, z*) ≥ E[OPT] for i.i.d. requests from a finitely supported D
-- statement:
--   Lemma 3.1 (arXiv:2607.01516v1, p. 16). For $T$ i.i.d. requests from a distribution $D$ of finite support, any capacity $B\ge1$ and initial inventory $B_0\in[0,B]$, if $(y^*,z^*)$ is an optimal solution of LPIID then $\mathrm{LP}(y^*,z^*)$ is at least the expected profit of the optimal offline algorithm.
--
--   Differences from the source:
--   - encoding: D has support size K: type k is (b(k), s(k)) with probability p(k) (p. 15) → FiniteTypeDist K: a PMF w on Fin K with w k ≠ 0 and pairwise distinct tuples (b(k), s(k)), b(k) ∈ ℝ ∪ {+∞}; reason: support of size K means K distinct tuples of positive probability; Algorithms 3 and 4 read the type off the tuple
--   - encoding: LPIID objective T Σ_k (s(k) y_k - b(k) z_k) with b(k) possibly +∞ → IIDFeasible adds z_k = 0 when b(k) = +∞, and the objective uses b(k) only where it is finite; reason: a buy at price +∞ is impossible (objective -∞); optimal solutions and every statement about them are unchanged
--   - encoding: expected profit of the optimal offline algorithm (p. 3) → expectedOPT = ∫ OPT ∂law, OPT(x) = maximum profit over all action sequences on the realization x (pathwise, no reordering, capacity respected at every time); reason: Lean model of the prophet benchmark; maximising over all sequences with unavailable actions skipped equals maximising over feasible sequences
--   - generalization: standing conventions T ≥ B0 and B ≤ B0 + T (p. 3) → not assumed; reason: the conventions are 'only for simplicity' (p. 3) and the proof does not use them; the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma 3.1, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 3.1 (relaxation; arXiv:2607.01516v1, p. 16). For `T` i.i.d. requests from a finitely
supported distribution `D`, any capacity `B` and initial inventory `B0`, if `(y*, z*)` is an optimal
solution of `LPIID` then `LP(y*, z*)` is at least the expected profit of the optimal offline
algorithm. -/
theorem lemma_3_1 {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (hB : 1 ≤ B) (hB0 : B0 ≤ B)
    (y z : Fin K → ℝ) (hopt : d.IIDOptimal T B B0 y z) :
    (d.iidInstance T B B0 hB hB0).expectedOPT ≤ d.IIDLP T y z := by sorry

end AsymTradingProphets
