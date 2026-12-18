-- Prove2me | Theorems.hex_fa.hex_7f.Thm_EFXMultigraph_lemma_7_4
-- name    : EFXMultigraph.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:12.633409+00:00
-- url     : https://prove2.me/theorems/fa7f200b-312c-520b-b2ee-c1393b00c533
-- title:
--   Lemma 7.4 — a support pair with X_t ⪰_t D_t(X) ∪ a_{t,p} for all resenters p ≠ t yields complete EFX in polynomial time
-- statement:
--   Lemma 7.4 (arXiv:2606.18665v1, p. 18). Given a height-one $X$, if there is a support pair $(s,t)$ such that $s$ resents nobody and $X_t\succeq_tD_t(X)\cup a_{t,p}$ for every $p\to q$ with $p\ne t$, we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
-- source:
--   arXiv:2606.18665v1, Lemma 7.4, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 7.4 (arXiv:2606.18665v1, p. 18). Given a height-one allocation `X`, if there is a support
pair `(s, t)` such that `s` does not resent any agent and for every `p → q` with `p ≠ t` we have
`X_t ⪰_t D_t(X) ∪ a_{t,p}`, we can construct a complete EFX allocation in polynomial time. -/
theorem lemma_7_4 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X s y) ∧
        ∀ p q, Resents U X p q → p ≠ t → I.v t (Dset U X t ∪ U.a t p) ≤ I.v t (X t) := by sorry

end EFXMultigraph
