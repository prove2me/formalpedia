-- Prove2me | Theorems.hex_f9.hex_a9.Thm_EFXMultigraph_lemma_G_5_v2
-- name    : EFXMultigraph.lemma_G_5_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:09:47.714332+00:00
-- url     : https://prove2.me/theorems/f9a98f98-dffe-5a4f-9374-3b28f71a641e
-- title:
--   Lemma G.5 (exactly-one form)
-- statement:
--   This is **Lemma G.5**.
--
--   Let $X$ be a height-one allocation and $k,u,v$ distinct agents such that:
--
--   - $k$ is not resented;
--   - every agent other than $k$ holds exactly one unit bundle;
--   - $v$ weak most-resents $u$.
--
--   Suppose there is a resent edge $k\to r$ with
--   $$X_r\prec_r A_r(X)\cup b_{k,r}.$$
--   Then a complete EFX allocation can be constructed in polynomial time.
--
--   The construction sets $X'_r=A_r(X)\cup b_{k,r}$ and $X'_k=a_{k,r}$; then $(k,r)$ is a support pair and Lemma D.1 applies.
--
--   **Formalization Note** The hypotheses are the parts of FP1, FP2 and FP4 that the proof uses. FP2 is strengthened to *exactly one* unit bundle, as required by Lemma D.1; this holds after every application of (F1).
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, p. 61, Lemma G.5 (with Lemma D.1)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_5_v2 :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, [k, u, v].Nodup ∧ IsHeightOne U X ∧ ¬ IsResented U X k ∧
        (∀ x, x ≠ k → HoldsExactlyOneUnit U X x) ∧ WeakMostResents U X v u ∧
        ∃ r : Fin n, Resents U X k r ∧ I.v r (X r) < I.v r (Aset U X r ∪ U.b k r) := by sorry

end EFXMultigraph
