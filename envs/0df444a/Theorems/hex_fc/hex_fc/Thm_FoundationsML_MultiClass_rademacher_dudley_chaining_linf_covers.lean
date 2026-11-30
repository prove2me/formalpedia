-- Prove2me | Theorems.hex_fc.hex_fc.Thm_FoundationsML_MultiClass_rademacher_dudley_chaining_linf_covers
-- name    : FoundationsML.MultiClass.rademacher_dudley_chaining_linf_covers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:45:46.727763+00:00
-- url     : https://prove2.me/theorems/fcfc293a-538f-5723-8588-f4ffdeda2863
-- title:
--   Discrete Dudley chaining: $\mathfrak R_{S'}(F)\le2\sum_{k=1}^N(\epsilon_k+\epsilon_{k-1})\sqrt{\log\mathcal N_\infty(\epsilon_k,F,S')/n}+\epsilon_N$
-- statement:
--   This is the discrete form of Dudley's entropy integral that Lei, Dogan, Zhou and Kloft use (Lemma 22 (c), eq. (53)) to bound the empirical Rademacher complexity of a loss class by its $\ell_\infty$-covering numbers. It is the chaining step in their covering-number route to generalization bounds (Theorem 23 and Theorem 6).
--
--   Let $n\ge1$ and identify a class of real-valued functions on a sample $S'=\{\tilde z_1,\dots,\tilde z_n\}$ with a nonempty set $F\subseteq\mathbb R^n$ of value vectors $f=(f(\tilde z_1),\dots,f(\tilde z_n))$. For $\delta\ge0$, an $(\delta,\ell_\infty)$-cover of $F$ is a finite set $C\subseteq\mathbb R^n$ such that every $f\in F$ has some $c\in C$ with $\max_i|f_i-c_i|\le\delta$. The covering number $\mathcal N_\infty(\delta,F,S')$ is the least cardinality of such a cover. The empirical Rademacher complexity is
--   $$
--   \mathfrak R_{S'}(F)=\mathbb E_\sigma\sup_{f\in F}\frac1n\sum_{i=1}^n\sigma_if_i ,
--   $$
--   where $\sigma_1,\dots,\sigma_n$ are independent uniform signs.
--
--   Let $(\epsilon_k)_{k\ge0}$ be a non-increasing sequence of non-negative numbers with
--   $$
--   \epsilon_0\ \ge\ \sup_{f\in F}\Big(\frac1n\sum_{i=1}^nf_i^2\Big)^{1/2}.
--   $$
--   Let $N\ge0$ be an integer such that $F$ has a finite $(\epsilon_k,\ell_\infty)$-cover for every $1\le k\le N$. Then
--   $$
--   \mathfrak R_{S'}(F)\ \le\ 2\sum_{k=1}^N(\epsilon_k+\epsilon_{k-1})\sqrt{\frac{\log\mathcal N_\infty(\epsilon_k,F,S')}{n}}\ +\ \epsilon_N .
--   $$
--
--   The bound trades the resolution $\epsilon_N$ of the finest cover against the entropy of the intermediate scales. Combined with fat-shattering estimates of covering numbers (Lemma 22 (a), (b)), it gives the paper's bounds with only logarithmic dependence on the number of classes.
--
--   **Formalization Note** The paper assumes $\epsilon_k\downarrow0$; only monotonicity and non-negativity are used, so the statement assumes just these. The paper's bound is trivial when some covering number is infinite, so finiteness of the covers at scales $\epsilon_1,\dots,\epsilon_N$ is stated as a hypothesis. The covering number is `sInf` of the cardinalities of $(\delta,\ell_\infty)$-covers, the expectation over signs is the average over all $2^n$ sign vectors, and the supremum is `iSup` over the subtype $F$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.2, Lemma 22 (c), eq. (53), p. 29

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem rademacher_dudley_chaining_linf_covers {n : ℕ} (hn : 1 ≤ n) (F : Set (Fin n → ℝ)) (hF : F.Nonempty)
    (ε : ℕ → ℝ) (hε : Antitone ε) (hεpos : ∀ k, 0 ≤ ε k)
    (hε0 : ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ ε 0) (N : ℕ)
    (hcov : ∀ k ∈ Icc 1 N, ∃ C : Finset (Fin n → ℝ), ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ ε k) :
    let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
      ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ δ}
    (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) ≤
      2 * ∑ k ∈ Icc 1 N, (ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n) + ε N := by sorry

end FoundationsML.MultiClass
