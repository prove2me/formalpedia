-- Prove2me | Theorems.hex_dd.hex_92.Thm_FourBlockIP_FPT_lemma_3_one_heavy
-- name    : FourBlockIP.FPT.lemma_3_one_heavy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:40:17.548683+00:00
-- url     : https://prove2.me/theorems/dd92feed-3796-525a-abd1-3001f3605018
-- title:
--   Lemma 3 of KLL: with one heavy multiplier, $2x-kv_{i^*}\in kP$
-- statement:
--   Let $d,k\in\mathbb Z_{\ge0}$ with $2d\le k$, let $\ell\le d+1$, and let $x=\sum_{i\in[\ell]}\lambda_iv_i$ with $v_i\in\mathbb R^n$, $\lambda_i\ge0$ and $\sum_i\lambda_i=k$. Suppose there is an index $i^*$ such that $\lambda_i<1$ for all $i\neq i^*$. Then:
--
--   1. $\lambda_{i^*}\ge k-(\ell-1)$;
--   2. $2x-kv_{i^*}$ is a nonnegative combination of the $v_i$ with total weight $k$: $$2x-kv_{i^*}=\sum_{i\neq i^*}2\lambda_iv_i+(2\lambda_{i^*}-k)v_{i^*},$$ with all coefficients nonnegative, in particular $2\lambda_{i^*}-k\ge k-2d\ge0$.
--
--   In Lemma 3 of Koutecký–Lassota–Ligthart, the $v_i$ are the at most $d+1$ Carathéodory vertices of an integral polytope $P$ of affine dimension $d\le k/2$. This is the second case of the argument. With $p=x-kv_{i^*}$, both $x-p=kv_{i^*}$ and $x+p=2x-kv_{i^*}$ lie in $kP$, and $p\neq0$ whenever $x$ is not a vertex of $kP$.
--
--   **Formalization Note** The vertices are indexed by `Fin ℓ`; the hypothesis that $i^*$ is the only heavy index is stated as $\lambda_i<1$ for $i\neq i^*$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 5, proof of Lemma 3 (variant of [PR21, Thm 3.1]): 'Otherwise, there is only one index i* so that λ_{i*} ≥ 1. In this case, Σ_{i∈[ℓ]∖{i*}} λ_i ≤ ℓ − 1, which shows that λ_{i*} ≥ k − (ℓ − 1). Set p = x − k v_{i*} ... x + p = 2x − k v_{i*} = Σ_{i∈[ℓ]∖{i*}} 2λ_i v_i + (2λ_{i*} − k)v_{i*} ∈ kP since 2λ_{i*} − k ≥ 2k − 2ℓ + 2 − k ≥ k + 2 − 2(d + 1) = k − 2d ≥ 0.'

import Mathlib

namespace FourBlockIP.FPT

theorem lemma_3_one_heavy {ℓ n : ℕ} (k d : ℕ) (hd : 2 * d ≤ k) (hℓ : ℓ ≤ d + 1)
    (v : Fin ℓ → Fin n → ℝ) (lam : Fin ℓ → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = k) (istar : Fin ℓ) (hsmall : ∀ i, i ≠ istar → lam i < 1) :
    (k : ℝ) - ((ℓ : ℝ) - 1) ≤ lam istar ∧
    ∃ μ : Fin ℓ → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = k ∧
      ∑ i, μ i • v i = (2 : ℝ) • ∑ i, lam i • v i - (k : ℝ) • v istar := by sorry

end FourBlockIP.FPT
