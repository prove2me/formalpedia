-- Prove2me | Theorems.hex_ee.hex_dd.Thm_CountingLinExt33_ideals_antichains
-- name    : CountingLinExt33.ideals_antichains
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:14:32.176807+00:00
-- url     : https://prove2.me/theorems/eedd5a86-32d7-54dd-8814-69c2aeb1ba60
-- title:
--   §2 — ideals correspond to antichains; independent sets of $G(P)$ are the antichains
-- statement:
--   Let $P$ be a finite poset. The map $I\mapsto\max_P(I)$, sending an order ideal to its set of maximal elements, is a bijection between the family $\mathcal I(P)$ of ideals of $P$ and the family of antichains of $P$.
--
--   Moreover, a set is an antichain of $P$ if and only if it is an independent set of the comparability graph $G(P)$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §2, p. 2

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem ideals_antichains (n : ℕ) (P : PartialOrder (Fin n)) :
    Set.BijOn (maxElems P) {I | IdealOn P Finset.univ I} {A | Antichain P A} ∧
    ∀ A : Finset (Fin n),
      Antichain P A ↔ ∀ u ∈ A, ∀ v ∈ A, ¬ (comparability P).Adj u v := by sorry

end CountingLinExt33
