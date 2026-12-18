-- Prove2me | Theorems.hex_f6.hex_a3.Thm_EFXMultigraph_alg4_poly
-- name    : EFXMultigraph.alg4_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:11.185402+00:00
-- url     : https://prove2.me/theorems/f6a36f01-e4a5-5957-a3ee-a2fa38011b24
-- title:
--   Greedy Orientation followed by Remove Trees in polynomial time
-- statement:
--   Fix a multigraph instance with cancelable valuations and unit bundles $a_{i,j}, b_{i,j}$ (Definition 2.2). There is a single value-oracle algorithm which, given the multigraph and the tables of unit bundles, computes a simple height-one allocation (Definition 2.10) with at most $p(n+m)$ value queries, for a fixed polynomial $p$.
--
--   The algorithm is the first two steps of the proof of Theorem 3.4: run Algorithm 1 (Greedy Orientation), which yields a simple allocation by Lemma 2.14, and then Algorithm 4 (Remove Trees), which turns it into a simple height-one allocation by Lemma 4.5.
--
--   **Formalization Note** The algorithm is an `OracleProg` receiving the multigraph and the tables $(a, b)$; correctness is stated for every `UnitBundles I` with these tables.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma 2.14 (p. 10), Algorithms 1 and 4 (pp. 10, 14), Lemma 4.5 (p. 14); Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem alg4_poly :
    ∃ (A : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → OracleProg n m (Alloc n m))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I), I.Cancelable →
        IsSimpleHeightOne U ((A n m I.graph U.a U.b).eval I.v) ∧
          (A n m I.graph U.a U.b).queries I.v ≤ p.eval (n + m) := by sorry

end EFXMultigraph
