-- Prove2me | Theorems.hex_f1.hex_55.Thm_MajorityDepthThree_Exact_Cover_case_S2
-- name    : MajorityDepthThree.Exact.Cover.case_S2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:09.978426+00:00
-- url     : https://prove2.me/theorems/f1559513-bc04-4699-adf8-0743de06cd0c
-- title:
--   Theorem 5.15 (S2): one 2-clause
-- statement:
--   Throughout, $V$ is a finite ground set of size $n$, $F$ is a valid monotone CNF on $V$ whose clauses have at most three variables, $\mathcal T(F)$ is its family of transversals (subsets of $V$ meeting every clause), $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, and $C_F=C_{\mathcal T(F)}(r,q)$ is the covering value. The induction hypothesis $\mathrm{IH}(n)$ says that every valid monotone CNF of width at most three on a ground set of size less than $n$ satisfies $C_G\le b(k)p^{|V(G)|}$, where $k$ is its number of 2-clauses and $b(0)=1$, $b(1)=c_1=\frac1{2-q}$, $b(2)=c_2=c_1^2$, $b(k)=c_3=r$ for $k\ge3$.
--
--   Assume $\mathrm{IH}(n)$, $F$ is reduced, $(ab)$ is a 2-clause of $F$ and no other 2-clause of $F$ contains $a$ or $b$.
--
--   Then
--
--   $$C_F\le c_1\,p^{n}.$$
--
--   This is statement S2 of Theorem 5.15, Section 5.6.1 (restrictions $a=1$ and $a=0,b=1$, or the isolated-pair product).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.16, Section 5.6.1

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem case_S2 {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (a b : α) (hab : a ≠ b)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (honly : ∀ c ∈ F, c.1.card = 2 → (a ∈ c.1 ∨ b ∈ c.1) →
      c = (({a, b} : Finset α), (∅ : Finset α))) :
    coverValue (transversals V F) r q ≤ c₁ * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
