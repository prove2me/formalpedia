-- Prove2me | Theorems.hex_e1.hex_38.Thm_EFXMultigraph_lemma_D_2_ne
-- name    : EFXMultigraph.lemma_D_2_ne
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:12:34.880549+00:00
-- url     : https://prove2.me/theorems/e13876b2-8d61-5797-88c6-6603e39a5cb8
-- title:
--   Lemma D.2 (distinct $k \neq \ell$): a weak most-resent pair and $D_j \cup a_{j,k} \succ_j X_j$ yield EFX
-- statement:
--   This is Lemma D.2 of the source with the agents $k$ and $\ell$ required to be distinct, as the source's "four agents $i,j,k,\ell$" intends.
--
--   Let $X$ be a height-one allocation. Suppose there are agents $i, j, k, \ell$ with $k \neq \ell$ such that
--
--   1. $\ell \to j$ ($\ell$ resents $j$);
--   2. $k$ weak most-resents $i$: $k$ is non-resented, $i$ resents nobody, $X_i = a_{i,k}$, and $a_{k,i}$ is a most valuable unit bundle of $E_k$ for $k$;
--   3. every agent other than $\ell$ holds at most one unit bundle;
--   4. agent $j$ strictly prefers $D_j(X) \cup a_{j,k}$ to her bundle:
--   $$D_j(X)\cup a_{j,k} \succ_j X_j,$$
--   where $D_j(X)=\bigcup_{x\in R(X)} b_{x,j}$ is the union of the unit bundles $b_{x,j}$ over the resented agents $x$.
--
--   Then a complete EFX allocation can be computed with polynomially many value queries.
--
--   The lemma constructs a support pair $(\ell, j)$ satisfying the hypotheses of Lemma D.1; it is used for main case C (Corollary D.3) and in the analysis of main case F (Lemma G.6).
--
--   **Formalization Note** The platform statement of Lemma D.2 (`EFXMultigraph.lemma_D_2`) does not require $k \neq \ell$; this theorem is the case $k \neq \ell$ covered by the source's proof.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix D, Lemma D.2, p. 45

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma D.2 (arXiv:2606.18665v1, p. 45), with the agents `k` and `ℓ` distinct (the paper's
"four agents"). Suppose `X` is height-one and there are agents `i, j, k ≠ ℓ` with `ℓ → j`, `k` weak
most-resenting `i`, only `ℓ` possibly holding more than one unit bundle, and
`D_j(X) ∪ a_{j,k} ≻_j X_j`. Then we can construct a complete EFX allocation in polynomial time. -/
theorem lemma_D_2_ne :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j k l : Fin n, k ≠ l ∧ Resents U X l j ∧ WeakMostResents U X k i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) := by sorry

end EFXMultigraph
