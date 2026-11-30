-- Prove2me | Theorems.hex_f4.hex_e8.Thm_MajorityDepthThree_Exact_Cover_case_S4_matching
-- name    : MajorityDepthThree.Exact.Cover.case_S4_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:41.863881+00:00
-- url     : https://prove2.me/theorems/f4e8684d-77a3-4ffe-bf05-936cc4db98df
-- title:
--   Theorem 5.15 (S4): three disjoint pairs
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced, $F$ contains $(ab),(cd),(ef)$ with six distinct variables, and no 2-clause other than $(ab)$ contains $a$ or $b$.
--
--   Then
--
--   $$C_F\le c_3\,p^{n}.$$
--
--   Section 5.6.3.5 (three disjoint pairs).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.17-18, Section 5.6.3.5

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S4_matching {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b c d e f : α)
    (hdist : [a, b, c, d, e, f].Nodup)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({c, d} : Finset α), (∅ : Finset α)) ∈ F)
    (h3 : (({e, f} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ g ∈ F, g.1.card = 2 → (a ∈ g.1 ∨ b ∈ g.1) →
      g = (({a, b} : Finset α), (∅ : Finset α))) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
