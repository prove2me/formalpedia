-- Prove2me | Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4
-- name    : EFXMultigraph.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:37.604749+00:00
-- url     : https://prove2.me/theorems/e71443fa-45e1-5060-8bde-a02fce2d1e4c
-- title:
--   Theorem 3.4 — complete EFX allocations exist on multigraphs under cancelable valuations and are computable in polynomial time
-- statement:
--   Theorem 3.4 (arXiv:2606.18665v1, p. 11). For any multigraph instance, there exists a complete EFX allocation under cancelable valuations. Moreover, such allocations can be computed in polynomial time.
--
--   Differences from the source:
--   - reading: "such allocations can be computed in polynomial time" (no machine model fixed; comparisons elementary) → one value-oracle program family A, receiving only the multigraph (n, m and the edge endpoints) and reading valuations only through value queries, outputs a complete EFX allocation of every cancelable multigraph instance with at most p(n+m) queries, for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations and treats valuation comparisons as elementary (pp. 7, 11, 34)
--   - reading: any multigraph instance (footnote 4: a multigraph may contain multiple edges between the same pair of vertices) → Multigraph: every good joins two distinct agents (parallel edges allowed, no self-loops); reason: the paper's goods are edges between pairs of agents (E_{i,j} for a pair i, j, p. 7) and its unit-bundle and orientation machinery has no notion of a loop; footnote 4 extends graphs only by parallel edges
-- source:
--   arXiv:2606.18665v1, Theorem 3.4, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- **Theorem 3.4** (arXiv:2606.18665v1, p. 11). For any multigraph instance, there exists a complete
EFX allocation under cancelable valuations. Moreover, such allocations can be computed in
polynomial time: one value-oracle algorithm, receiving only the multigraph, returns a complete EFX
allocation of every cancelable multigraph instance with at most `p(n + m)` value queries, for a
fixed polynomial `p`. -/
theorem theorem_3_4 :
    (∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable → ∃ X : Alloc n m, IsCompleteEFX I.v X) ∧
    ∃ (A : ∀ n m : ℕ, Multigraph n m → OracleProg n m (Alloc n m)) (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
        IsCompleteEFX I.v ((A n m I.graph).eval I.v) ∧
          (A n m I.graph).queries I.v ≤ p.eval (n + m) := by sorry

end EFXMultigraph
