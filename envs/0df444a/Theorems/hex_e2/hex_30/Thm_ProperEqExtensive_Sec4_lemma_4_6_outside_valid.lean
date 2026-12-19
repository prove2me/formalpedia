-- Prove2me | Theorems.hex_e2.hex_30.Thm_ProperEqExtensive_Sec4_lemma_4_6_outside_valid
-- name    : ProperEqExtensive.Sec4.lemma_4_6_outside_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:28:28.261942+00:00
-- url     : https://prove2.me/theorems/e230927a-e838-5335-b393-7e9a40adbde3
-- title:
--   Lemma 4.6: the outside-$S^*$ choice $\lambda^*(s)=\frac{x^*[\sigma^*]}{4N^2d}\varepsilon^{N(s)}$ is admissible
-- statement:
--   Let $N,d\ge1$, $0<\varepsilon\le1$ and $k\in\mathbb N$. Let $x=x^*[\sigma^*]>0$ and $\ell=\lambda(s_{\sigma^*})$ with $x\le N\ell$ (Lemma 4.3(1)). Then the value
--
--   $$t\;=\;\frac{x^*[\sigma^*]}{4N^2d}\,\varepsilon^{k}$$
--
--   satisfies
--
--   $$0<t\le\frac{\lambda(s_{\sigma^*})}{2Nd}.$$
--
--   This is the validity claim in the last step of the proof of Lemma 4.6. For a vertex $s\notin S^*$ with $\sigma^*$ the anchor minimizing $\lambda(s_{\sigma'})$, the paper sets $\lambda^*(s)$ to such a value with $k=N(s)$, the number of strictly better vertices. It asserts $\lambda^*(s)\le\bar\lambda(s)=\min_{\sigma'}\lambda(s_{\sigma'})/(2Nd)=\lambda(s_{\sigma^*})/(2Nd)$, so this choice is admissible for the free coefficient $\alpha(s)$.
--
--   **Note on the exponent.** The paper prints $\varepsilon^{-N(s)}$. With a negative exponent the bound fails, e.g. for $N=2$, $d=1$, $\varepsilon=\tfrac1{10}$, $N(s)=1$, $x=2\ell$. Worse vertices must also receive smaller probability. The intended exponent is therefore $+N(s)$, which is what is stated here.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.6, definition of λ*(s) for s ∉ S* and the claim λ*(s) ≤ λ̄(s), p. 13 (PDF p. 15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_outside_valid (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) :
    0 < x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ∧
      x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ lσ / (2 * N * d) := by sorry

end ProperEqExtensive.Sec4
