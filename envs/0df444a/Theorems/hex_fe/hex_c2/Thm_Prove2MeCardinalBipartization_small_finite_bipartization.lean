-- Prove2me | Theorems.hex_fe.hex_c2.Thm_Prove2MeCardinalBipartization_small_finite_bipartization
-- name    : Prove2MeCardinalBipartization.small_finite_bipartization
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-02T05:05:23.432061+00:00
-- url     : https://prove2.me/theorems/fec2186a-4cd0-5bae-80af-f39080f11c90
-- title:
--   Strict all-orders deletion bound above every infinite cardinal
-- statement:
--   For every positive real ε and every infinite cardinal κ, there exists a simple graph with no proper coloring by a type of cardinality κ such that every nonempty finite vertex subset admits a two-coloring with fewer than n^(1+ε) monochromatic edges. [Original source](https://users.renyi.hu/~p_erdos/1982-24.pdf#page=7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-arbitrary-cardinal-bipartization/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-arbitrary-cardinal-bipartization/REVIEW.md)
-- source:
--   Erdős, Problems and results on finite and infinite combinatorial analysis II (1982 reprint), §3, p. 137, https://users.renyi.hu/~p_erdos/1982-24.pdf#page=7

import Definitions.hex_13.hex_bf.Def_Prove2MeCardinalBipartization

open Prove2MeCardinalBipartization

open scoped BigOperators

universe u

theorem Prove2MeCardinalBipartization.small_finite_bipartization (ε : ℝ) (hε : 0 < ε) (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V),
      (¬ ∃ c : V → κ.out, ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) ∧
      ∀ S : Finset V, S.Nonempty → ∃ c : V → Bool,
        (orderedSameColorEdges G S c : ℝ) < 2 * (S.card : ℝ) ^ (1 + ε) := by sorry
