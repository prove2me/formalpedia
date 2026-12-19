-- Prove2me | Theorems.hex_e1.hex_3c.Thm_MOSJuntas_theorem_12
-- name    : MOSJuntas.theorem_12
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:29:33.994979+00:00
-- url     : https://prove2.me/theorems/e13c2e6d-6480-52ae-8a43-124db49bc473
-- title:
--   Theorem 12 (Mossel–O'Donnell–Servedio) — strongly balanced functions have low $\mathbb F_2$-degree
-- statement:
--   Let $g:\{0,1\}^n\to\{0,1\}$ be a Boolean function that is neither $\mathrm{PARITY}_n$ nor its negation. Suppose $g$ is *strongly balanced up to size $t$*: its Fourier coefficients satisfy $\hat g(S)=0$ for every $S\subseteq[n]$ with $|S|<t$, including $S=\emptyset$. Then $g$ is computed by a multilinear polynomial over $\mathbb F_2$ of total degree at most $n-t$:
--
--   $$\deg_{\mathbb F_2}(g)\;\le\; n-t.$$
--
--   This is the $\mathbb F_2$ half of the structural dichotomy behind the Mossel–O'Donnell–Servedio junta-learning algorithm. A $k$-junta whose low-order Fourier coefficients all vanish is a low-degree $\mathbb F_2$-polynomial, so it can be learned by Gaussian elimination over the monomials of degree at most $k-t$. Theorem 13 handles the biased case, and together they give learning in time $n^{\omega k/(\omega+1)}\cdot\mathrm{poly}(2^k,n)$.
--
--   **Conventions.** Boolean values are encoded as $\mathrm{true}\mapsto -1$, $\mathrm{false}\mapsto +1$, as in the source's $\langle\mathbb R,+1,-1\rangle$-representation. The Fourier coefficient $\hat g(S)$ is $2^{-n}\sum_x \chi_S(x)\,g(x)$ with $\chi_S(x)=\prod_{i\in S}(-1)^{x_i}$. The formal statement uses the unnormalised sum, which vanishes exactly when $\hat g(S)$ does. $\mathbb F_2$-degree is the least total degree of an `MvPolynomial (Fin n) (ZMod 2)` that agrees with $g$ on $\{0,1\}^n$. The bound $n-t$ uses natural-number subtraction. When $t\ge n\ge1$ the hypotheses force $g=\pm\mathrm{PARITY}_n$, so that case is vacuous.
-- source:
--   E. Mossel, R. O'Donnell and R. A. Servedio, "Learning juntas", Proceedings of the 35th Annual ACM Symposium on Theory of Computing (STOC 2003), pp. 206-212 (author preprint https://www.cs.cmu.edu/~odonnell/papers/juntas.pdf; journal version "Learning functions of k relevant variables", J. Comput. Syst. Sci. 69(3):421-434, 2004), Section 4, Definition 11 (strongly balanced / strongly biased up to size t: \hat g(S)=0 for all 1<=|S|<t, with \hat g(\emptyset)=0, resp. !=0; the definitions are credited there to Bernasconi) and Theorem 12 (p. 8 of the preprint): "Let g not in {PARITY_n, not PARITY_n} be a Boolean function on n bits which is strongly balanced up to size t. Then deg_F2(g) <= n - t." Stated verbatim, with F_2-degree expressed as the existence of an F_2 polynomial (MvPolynomial over ZMod 2) of total degree <= n - t representing g.

import Mathlib

theorem MOSJuntas.theorem_12 {n t : ℕ} (g : (Fin n → Bool) → Bool)
    (hpar : g ≠ fun x => decide (Odd (Finset.univ.filter (fun i => x i = true)).card))
    (hnpar : g ≠ fun x => !decide (Odd (Finset.univ.filter (fun i => x i = true)).card))
    (hbal : ∀ S : Finset (Fin n), S.card < t →
      ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) = 0) :
    ∃ p : MvPolynomial (Fin n) (ZMod 2), p.totalDegree ≤ n - t ∧
      ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ZMod 2) else 0) p = if g x then 1 else 0 := by sorry
