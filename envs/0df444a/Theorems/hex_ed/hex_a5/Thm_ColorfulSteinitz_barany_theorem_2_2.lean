-- Prove2me | Theorems.hex_ed.hex_a5.Thm_ColorfulSteinitz_barany_theorem_2_2
-- name    : ColorfulSteinitz.barany_theorem_2_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:51.339517+00:00
-- url     : https://prove2.me/theorems/eda59b7b-69ab-546d-a322-5c18415d333f
-- title:
--   Bárány Theorem 2.2: $U(K)\le2V(K)$ (sign constants transfer to matrix Steinitz)
-- statement:
--   Let $E$ be a real normed space, $L,V\in\mathbb R$, and let $A=\{a^j_i\}$ be a $k\times n$ matrix with entries $a^j_i\in E$, $\|a^j_i\|\le L$, and total sum zero:
--
--   $$\sigma_n(A)=\sum_{j=1}^k\sum_{i=1}^na^j_i=0 .$$
--
--   Assume the sign property with constant $V$. For every $p$ and every $k\times p$ matrix $B=\{b^j_i\}$ with $\|b^j_i\|\le L$ there is a sign matrix $\varepsilon\in\{-1,1\}^{k\times p}$ with $\|\sigma_m(B^\varepsilon)\|=\|\sum_j\sum_{i\le m}\varepsilon^j_ib^j_i\|\le V$ for all $m\le p$. Then there is a row-permuted copy $C$ of $A$, i.e. permutations $\pi_1,\dots,\pi_k$ of $\{1,\dots,n\}$ with $c^j_i=a^j_{\pi_j(i)}$, such that
--
--   $$\|\sigma_m(C)\|=\Big\|\sum_{j=1}^k\sum_{i=1}^ma^j_{\pi_j(i)}\Big\|\le2V\qquad\text{for every }m\in\{0,\dots,n\}.$$
--
--   This is Theorem 2.2 of Bárány, the transference inequality $U(K)\le2V(K)$: the best Steinitz constant for matrices is at most twice the best sign-assignment constant. Combined with Lemma 2.1 ($V(K)\le2d-1$) it gives the matrix (colourful) Steinitz lemma $\|\sigma_m(C)\|\le4d-2$ (Theorem 1.3). That lemma underlies the proximity and Graver-type bounds used by Ligthart and Koutecký–Lassota–Ligthart for block-structured integer programs.
--
--   **Formalization Note** The norm is that of an arbitrary real normed space rather than the norm on $\mathbb R^d$ with unit ball $K$, and the entry bound is a general $L$ instead of $1$. The sign hypothesis is assumed for matrices of every width $p$, matching the use of $V(K)$ on the auxiliary $k\times\lfloor n/2\rfloor$ matrix in Bárány's proof.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, p. 3, Theorem 2.2 ('For every k ≥ 1, U(K) ≤ 2V(K).'), proof in Section 3, pp. 3–5 (pairing b^j_i = ½(a^j_{2i−1} − a^j_{2i}), placing the pair at positions i and n+1−i according to ε^j_i). Cited as [8] for the colorful Steinitz lemma (Lemma 10) in Ligthart, used by Koutecký–Lassota–Ligthart, 4-Block IP is in FPT.

import Mathlib

namespace ColorfulSteinitz

theorem barany_theorem_2_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k n : ℕ)
    (a : Fin k → Fin n → E) (L V : ℝ) (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0)
    (hV : ∀ (p : ℕ) (b : Fin k → Fin p → E), (∀ j i, ‖b j i‖ ≤ L) →
      ∃ ε : Fin k → Fin p → ℝ, (∀ j i, ε j i = 1 ∨ ε j i = -1) ∧ ∀ m : ℕ, m ≤ p →
        ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i‖ ≤ V) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤ 2 * V := by
  sorry

end ColorfulSteinitz
