-- Prove2me | Theorems.hex_f9.hex_44.Thm_ChenCapacityTerminals_Exact_AppB_vertex_and_circulation_counts
-- name    : ChenCapacityTerminals.Exact.AppB.vertex_and_circulation_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:28:04.994683+00:00
-- url     : https://prove2.me/theorems/f944262b-ce7b-42fd-9154-6f626d7f87f7
-- title:
--   Proposition B.1: $N=4d+2+k[d+h(11d+1)]$ and $320khd$ circulation arcs
-- statement:
--   These are the vertex and circulation-arc counts in the proof of Proposition B.1 ("The separator marks"): "$N=4d+2+k[d+h(11d+1)]$ … The $10khd$ bridge leaves supply $320khd$ unit circulation arcs."
--
--   Let $d\ge3$ and let the blocks $W_1,\dots,W_h$ of one copy have sizes $w_i\le d$. One copy consists of:
--   1. the base triple $C_0=\{x,p,q\}$ with $d-3$ leaves attached to $x$;
--   2. for each $i$, the block $W_i$, its bridge $o_i$, the $d-w_i$ leaves attached to $a_i$, and the $10d$ leaves attached to $o_i$.
--
--   Then one copy has $d+h(11d+1)$ vertices. Together with the root and $4d+1$ guards, the $k$ copies give
--   $$N=4d+2+k\big[d+h(11d+1)\big].$$
--   Each of the $10d$ leaves of every bridge sends one unit to each of its next $32$ neighbours, giving $320khd$ unit circulation arcs in total.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, construction steps 1-3 and paragraph 'The separator marks' ('N = 4d + 2 + k[d + h(11d + 1)] ... The 10khd bridge leaves supply 320khd unit circulation arcs').

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

open Finset in
theorem vertex_and_circulation_counts (d h k : ℕ) (hd : 3 ≤ d) (w : ℕ → ℕ) (hw : ∀ i, w i ≤ d) :
    -- one copy: the base triple C₀ with its d - 3 leaves, and for each block i its w_i vertices,
    -- its bridge o_i, its d - w_i leaves and the 10 d leaves of the bridge
    (3 + (d - 3)) + ((range h).sum fun i => w i + 1 + (d - w i) + 10 * d) = d + h * (11 * d + 1) ∧
    -- with the root and 4d + 1 guards, the k copies give N = 4d + 2 + k [d + h (11 d + 1)]
    1 + (4 * d + 1) + k * ((3 + (d - 3)) + ((range h).sum fun i => w i + 1 + (d - w i) + 10 * d)) =
      4 * d + 2 + k * (d + h * (11 * d + 1)) ∧
    -- each of the 10 d leaves of every bridge sends one unit to its next 32 neighbours
    k * ((range h).sum fun _ => 10 * d * 32) = 320 * k * h * d := by sorry

end ChenCapacityTerminals.Exact.AppB
