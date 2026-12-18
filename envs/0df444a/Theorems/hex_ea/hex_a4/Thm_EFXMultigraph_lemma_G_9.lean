-- Prove2me | Theorems.hex_ea.hex_a4.Thm_EFXMultigraph_lemma_G_9
-- name    : EFXMultigraph.lemma_G_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:04.461691+00:00
-- url     : https://prove2.me/theorems/eaa45236-63c0-55eb-ae7b-5d50d8ce1ff6
-- title:
--   Lemma G.9 — main case F yields, in polynomial time, complete EFX or an allocation with FP1 and FP3–FP9
-- statement:
--   Lemma G.9 (arXiv:2606.18665v1, p. 62). If an allocation is in main case F, we can construct, in polynomial time, an allocation that is either a complete EFX allocation or satisfies FP1 and FP3–FP9.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.9, p. 62 (PDF 62)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.9 (arXiv:2606.18665v1, p. 62). If an allocation is in main case F, we can construct, in
polynomial time, an allocation that is either a complete EFX allocation or satisfies FP1 and
FP3–FP9. -/
theorem lemma_G_9 :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨ ∃ k u v : Fin n, FP1and3to8 U Y k u v ∧ FP9 U Y) := by sorry

end EFXMultigraph
