-- Prove2me | Theorems.hex_dc.hex_6e.Thm_AirrW2GreedyTreeDist_complete_tree_minimizes_distRadius
-- name    : AirrW2GreedyTreeDist.complete_tree_minimizes_distRadius
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:26:09.54553+00:00
-- url     : https://prove2.me/theorems/dc6e390a-8abb-5377-b039-d8d5a94ee1f4
-- title:
--   Stevanović–Ilić Theorem: $\rho(C(n, \Delta)) \le \rho(T)$
-- statement:
--   For every $n \ge 3$, $2 \le \Delta \le n-1$, and tree $T$ of max degree $\le \Delta$, $\rho(C(n,\Delta)) \le \rho(T)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-619V9J7XY08HA9NP`](https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-619V9J7XY08HA9NP, https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist

open SimpleGraph Finset
open AirrW2GreedyTreeDist

theorem AirrW2GreedyTreeDist.complete_tree_minimizes_distRadius (n Δ : ℕ) (hn : 3 ≤ n) (hΔ1 : 2 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hTree : T.IsTree) (hDeg : maxDeg T ≤ Δ) :
    distRadius (completeTree n Δ) ≤ distRadius T := by sorry
