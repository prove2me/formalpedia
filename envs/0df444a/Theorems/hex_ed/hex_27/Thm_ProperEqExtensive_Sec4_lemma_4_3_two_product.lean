-- Prove2me | Theorems.hex_ed.hex_27.Thm_ProperEqExtensive_Sec4_lemma_4_3_two_product
-- name    : ProperEqExtensive.Sec4.lemma_4_3_two_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:45:15.441115+00:00
-- url     : https://prove2.me/theorems/ed27083a-5be6-56e3-a787-4e085db98996
-- title:
--   Lemma 4.3(2): one $\hat\varepsilon$-small behavioral factor gives $\lambda(s)\le\hat\varepsilon\,x^*[\sigma]$
-- statement:
--   Let $(a_i)_{i\in I}$ and $(b_j)_{j\in J}$ be finite families of reals with $a_i\ge0$, $0\le b_j\le1$, and
--
--   $$\prod_{i\in I}a_i\le X .$$
--
--   Suppose some factor $b_{j_0}$, $j_0\in J$, satisfies $b_{j_0}\le\hat\varepsilon$. Then
--
--   $$\Bigl(\prod_{i\in I}a_i\Bigr)\Bigl(\prod_{j\in J}b_j\Bigr)\ \le\ \hat\varepsilon\,X .$$
--
--   This is the estimate behind item 2 of Lemma 4.3. A pure strategy $s$ through $\sigma$ has probability $\lambda(s)=\prod_{j'a':\,s[j'a']=1}\beta_{x^*}(a'|j')$ (equation (5)). The factors at decision points on the path to $\sigma$ (the $a_i$) multiply to $x^*[\sigma]$. If $s$ plays a suboptimal action $a$ at some $j\not\preceq\sigma$, then $\beta_{x^*}(a|j)\le\hat\varepsilon$ by $\hat\varepsilon$-sequential properness. Hence
--
--   $$\lambda(s)\le x^*[\sigma]\cdot\beta_{x^*}(a|j)\le\hat\varepsilon\,x^*[\sigma].$$
--
--   **Formalization Note** The behavioral probabilities are abstracted to the two families: `a` (path factors, product at most $X=x^*[\sigma]$) and `b` (off-path factors, each a probability).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.3 item 2 and its proof, with equation (5), p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_two_product {α β : Type} (I : Finset α) (J : Finset β) (a : α → ℝ) (b : β → ℝ)
    (X εh : ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hX : ∏ i ∈ I, a i ≤ X)
    (hb0 : ∀ j ∈ J, 0 ≤ b j) (hb1 : ∀ j ∈ J, b j ≤ 1) (j0 : β) (hj0 : j0 ∈ J) (hεh : b j0 ≤ εh) :
    (∏ i ∈ I, a i) * (∏ j ∈ J, b j) ≤ εh * X := by sorry

end ProperEqExtensive.Sec4
