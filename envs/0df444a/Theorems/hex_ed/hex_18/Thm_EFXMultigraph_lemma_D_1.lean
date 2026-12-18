-- Prove2me | Theorems.hex_ed.hex_18.Thm_EFXMultigraph_lemma_D_1
-- name    : EFXMultigraph.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:34.289731+00:00
-- url     : https://prove2.me/theorems/ed186153-c33a-5535-bb5a-91956983b750
-- title:
--   Lemma D.1 — a support pair with t's favourite bundle a_{t,s} and a weak most-resent pair outside yields complete EFX in polynomial time
-- statement:
--   Lemma D.1 (arXiv:2606.18665v1, p. 42). Suppose $X$ is height-one and $(s,t)$ is a support pair such that all agents except $t$ hold exactly one unit bundle, $t$ resents nobody, $a_{t,s}$ is $t$'s most valuable unit bundle, and some $p^\star,q^\star\notin\{s,t\}$ have $p^\star$ weak most-resenting $q^\star$. Then we can compute a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
-- source:
--   arXiv:2606.18665v1, Lemma D.1, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma D.1 (arXiv:2606.18665v1, p. 42). Suppose `X` is height-one and `(s, t)` is a support pair
such that all agents except `t` hold exactly one unit bundle, `t` does not resent anyone, `a_{t,s}`
is `t`'s most valuable unit bundle among all unit bundles, and there are agents `p⋆, q⋆ ∉ {s, t}`
with `p⋆` weak most-resenting `q⋆`. Then we can compute a complete EFX allocation in polynomial
time. -/
theorem lemma_D_1 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
        (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
        ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ WeakMostResents U X p' q' := by sorry

end EFXMultigraph
