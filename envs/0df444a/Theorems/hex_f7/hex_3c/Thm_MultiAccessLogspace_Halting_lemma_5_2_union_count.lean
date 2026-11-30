-- Prove2me | Theorems.hex_f7.hex_3c.Thm_MultiAccessLogspace_Halting_lemma_5_2_union_count
-- name    : MultiAccessLogspace.Halting.lemma_5_2_union_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:51.518853+00:00
-- url     : https://prove2.me/theorems/f73c5a28-e1b1-5d18-84e4-336ba3084056
-- title:
--   $(1+T+\cdots+T^{m-1})\,T\le(T+1)^m$
-- statement:
--   This is the counting inequality in the union bound of the proof of Lemma 5.2.
--
--   For all natural numbers $T$ and $m$,
--
--   $$
--   \bigl(1+T+T^2+\cdots+T^{m-1}\bigr)\cdot T\ \le\ (T+1)^m .
--   $$
--
--   In the source, $m=2t$, and the left side bounds $|I_{2t}(\vec H)|\cdot|x|$: the number of candidate random-bit tuples on which one of the simulated computations of $f$ may fail, times the number of output positions. Multiplying by the per-tuple error $\delta$ gives the bad-event bound $\delta\,(1+T+\cdots+T^{2t-1})\,T\le\delta\,(T+1)^{2t}<0.01$.
--
--   **Formalization Note** The geometric sum is `∑ j ∈ Finset.range m, T ^ j`; the inequality holds for all $T$ and $m$ (the source uses $m=2t$ and $T\ge|x|$).
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.2, proof of Lemma 5.2, 'Correctness' (PDF p. 11): "δ·|I_{2t}(H)|·|x| = δ·(1 + T + T^2 + ··· + T^{2t−1})·T = δT·(T^{2t}−1)/(T−1) ≤ δ·(T+1)^{2t} < 0.01"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_2_union_count (T m : ℕ) :
    (∑ j ∈ Finset.range m, T ^ j) * T ≤ (T + 1) ^ m := by sorry

end MultiAccessLogspace.Halting
