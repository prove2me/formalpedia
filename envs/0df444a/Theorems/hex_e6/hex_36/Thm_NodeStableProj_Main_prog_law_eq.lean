-- Prove2me | Theorems.hex_e6.hex_36.Thm_NodeStableProj_Main_prog_law_eq
-- name    : NodeStableProj.Main.prog_law_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:20.482196+00:00
-- url     : https://prove2.me/theorems/e6367570-eeea-5f70-a815-f2954032e3dd
-- title:
--   The tape-driven abstract algorithm has the output law of Algorithm 5 with the greedy fallback
-- statement:
--   Let `G` be a graph with vertex set `{1,…,n}`, `D, D̂` naturals and `ε̃ > 0`. For a uniformly random tape `t` (`tapeLaw`), the law of the output edge set `outE D̂ (lexEdges G) σ(t)`, where `σ(t)` is the final state of the abstract algorithm `trun D D̂ ((D+D̂)/2) ε̃` on the operations `aops n (lexEdges G)` reading `t`, equals the law of the edge set returned by Algorithm 5 (`alg5Law`, the fast-forwarded projection) with parameters `D, D̂, ε̃` and the greedy maximal bounded subgraph `Fg D̂` as fallback rule.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

open MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

namespace NodeStableProj.Main

theorem prog_law_eq (D Dh n : ℕ) (εt : ℝ) (hε : 0 < εt) (G : Graph) (hV : G.V = Finset.Icc 1 n) :
    tapeLaw.map (fun t => outO Dh (lexEdges G)
        (trun D Dh (((D : ℝ) + Dh) / 2) εt t (aops n (lexEdges G)) 0 AS.init))
      = (alg5Law D Dh εt (Fg Dh) G).map edgeOutput := by sorry

end NodeStableProj.Main
