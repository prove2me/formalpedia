-- Prove2me | Theorems.hex_e8.hex_64.Thm_MajorityDepthThree_Exact_Cover_dispatch_reduced
-- name    : MajorityDepthThree.Exact.Cover.dispatch_reduced
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:22.617405+00:00
-- url     : https://prove2.me/theorems/e8646dc4-07bc-4592-8ef0-6fdbbdb1dfb9
-- title:
--   Theorem 5.15 for reduced formulas
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$ and that $F$ is reduced, with $k$ 2-clauses.
--
--   Then
--
--   $$C_F\le b(k)\,p^{n}.$$
--
--   Theorem 5.15 for reduced formulas, split by the number of 2-clauses.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.16-18, Theorem 5.15

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem dispatch_reduced {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) :
    coverValue (transversals V F) r q ≤ coverBudget (twoClauseCount F) * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
