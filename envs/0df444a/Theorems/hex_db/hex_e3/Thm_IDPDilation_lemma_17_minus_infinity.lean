-- Prove2me | Theorems.hex_db.hex_e3.Thm_IDPDilation_lemma_17_minus_infinity
-- name    : IDPDilation.lemma_17_minus_infinity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:28:05.737215+00:00
-- url     : https://prove2.me/theorems/dbe3138a-5099-58c4-b583-f04084b301ad
-- title:
--   Lemma 17: $H\le\lambda c(l)+d(l)$ with $c\to-\infty$, $d$ bounded above, forces $H=-\infty$
-- statement:
--   Let $H\in\mathbb R\cup\{\pm\infty\}$, let $\lambda>0$, and let $c,d:\mathbb R\to\mathbb R$ be such that $c(l)\to-\infty$ as $l\to-\infty$ and $d$ is bounded above for all sufficiently negative $l$. If
--
--   $$H\le\lambda\,c(l)+d(l)\qquad\text{for all }l,$$
--
--   then $H=-\infty$.
--
--   This is the concluding step of the case $h(z_{i^*})=-\infty$ in the proof of Lemma 17 of Ligthart. There $H=h(0)$, $\lambda=\lambda_{i^*}$, $c(l)=\tilde h_l(z_{i^*})$ and $d(l)=\sum_{i\ne i^*}\lambda_i\tilde h_l(z_i)$: 'the former term converges to $-\infty$ as $l\to-\infty$ and the latter term is bounded from above', so $h(0)=-\infty$.
--
--   **Formalization Note** $H$ is an extended real (`EReal`); $-\infty$ is `⊥`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 19: 'If there is a z_{i*} in (10) so that h(z_{i*}) = −∞, we need to argue that h(0) = −∞ ... using a different separable convex objective function f̃_l(x) = Σ_j max{l, f_j(x_j)}. Note that h̃_l(z_{i*}) = min{f̃_l(x) | Ax = r + M[z_{i*};0], x in Z^n} converges to −∞ as l → −∞. Now, convex extensibility applied to h̃_l shows that h(0) ≤ h̃_l(0) ≤ Σ λ_i h̃_l(z_i) ≤ λ_{i*} h̃_l(z_{i*}) + Σ_{i≠i*} λ_i h̃_l(z_i), where the former term converges to −∞ as l → −∞ and the latter term is bounded from above.'

import Mathlib

namespace IDPDilation

theorem lemma_17_minus_infinity (H : EReal) (lam : ℝ) (hlam : 0 < lam) (c d : ℝ → ℝ)
    (hc : ∀ B : ℝ, ∃ l₀ : ℝ, ∀ l ≤ l₀, c l < B) (l₁ D : ℝ) (hd : ∀ l ≤ l₁, d l ≤ D)
    (hH : ∀ l : ℝ, H ≤ ((lam * c l + d l : ℝ) : EReal)) :
    H = ⊥ := by
  sorry

end IDPDilation
