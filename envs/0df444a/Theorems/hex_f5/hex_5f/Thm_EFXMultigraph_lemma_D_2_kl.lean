-- Prove2me | Theorems.hex_f5.hex_5f.Thm_EFXMultigraph_lemma_D_2_kl
-- name    : EFXMultigraph.lemma_D_2_kl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:12:35.896404+00:00
-- url     : https://prove2.me/theorems/f55f3f06-57f0-5c67-9a44-e0a370d2ed26
-- title:
--   Lemma D.2, degenerate case $k = \ell$
-- statement:
--   This is the degenerate case $k=\ell$ of the platform statement of Lemma D.2, which the source's proof does not cover (its update assigns $a_{\ell,j}$ to $\ell$ and $a_{k,i}$ to $k$, which requires $k\neq\ell$).
--
--   Let $X$ be a height-one allocation. Suppose there are agents $i, j, \ell$ such that
--
--   1. $\ell \to j$;
--   2. $\ell$ weak most-resents $i$: $\ell$ is non-resented, $i$ resents nobody, $X_i=a_{i,\ell}$, and $a_{\ell,i}$ is a most valuable unit bundle for $\ell$;
--   3. every agent other than $\ell$ holds at most one unit bundle;
--   4. $$D_j(X)\cup a_{j,\ell} \succ_j X_j,$$ where $D_j(X)=\bigcup_{x\in R(X)} b_{x,j}$.
--
--   Then a complete EFX allocation can be computed with polynomially many value queries.
--
--   Together with `EFXMultigraph.lemma_D_2_ne` (the case $k\neq\ell$) it gives the platform statement of Lemma D.2.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix D, Lemma D.2, p. 45 (degenerate case k = l of the platform statement)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- The degenerate case `k = ℓ` of Lemma D.2 (arXiv:2606.18665v1, p. 45) as stated on the platform:
`X` height-one, `ℓ → j`, `ℓ` weak most-resenting `i`, only `ℓ` possibly holding more than one unit
bundle, and `D_j(X) ∪ a_{j,ℓ} ≻_j X_j`. Then we can construct a complete EFX allocation in
polynomial time. -/
theorem lemma_D_2_kl :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j l : Fin n, Resents U X l j ∧ WeakMostResents U X l i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j l) := by sorry

end EFXMultigraph
