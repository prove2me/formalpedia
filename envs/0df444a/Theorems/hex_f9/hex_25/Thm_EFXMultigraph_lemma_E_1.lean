-- Prove2me | Theorems.hex_f9.hex_25.Thm_EFXMultigraph_lemma_E_1
-- name    : EFXMultigraph.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:27.718982+00:00
-- url     : https://prove2.me/theorems/f9253c48-102e-5975-a210-24863d53d60c
-- title:
--   Lemma E.1 — main case D: complete EFX in polynomial time, or a_{q_i,p} ⪰ b_{p,q_i} ∪ A_{q_i}(X) for 1 < i ≤ k
-- statement:
--   Lemma E.1 (arXiv:2606.18665v1, p. 46). Given an allocation in main case D, either we can construct a complete EFX allocation in polynomial time, or for all $1<i\le k$, $a_{q_i,p}\succeq_{q_i}b_{p,q_i}\cup A_{q_i}(X)$.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
--   - encoding: either we can construct (in polynomial time) or the inequalities hold → one polynomial-time algorithm succeeds on every main-case-D allocation for which the inequalities fail; reason: this is the uniform reading of the disjunction
-- source:
--   arXiv:2606.18665v1, Lemma E.1, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.1 (arXiv:2606.18665v1, p. 46). Given an allocation in main case D (root `p` resenting
`q_1, …, q_k`, notation of Appendix E), either we can construct a complete EFX allocation in
polynomial time, or for all `1 < i ≤ k`, `a_{q_i,p} ⪰_{q_i} b_{p,q_i} ∪ A_{q_i}(X)`. Formally: one
polynomial-time algorithm constructs a complete EFX allocation from every main-case-D allocation
for which (for some labelling as in Appendix E) the inequality fails for some `1 < i ≤ k`. -/
theorem lemma_E_1 :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n),
        CaseDSetup U X p d q l r ∧
          ¬ ∀ i : Fin (d + 1), 1 ≤ i.val →
            I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p) := by sorry

end EFXMultigraph
