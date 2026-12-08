-- Prove2me | Theorems.hex_e6.hex_a2.Thm_RandomizedPF_lemma_2_randomization
-- name    : RandomizedPF.lemma_2_randomization
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:55.84359+00:00
-- url     : https://prove2.me/theorems/e6a21faf-b397-5ed6-b197-d64ac185e1fb
-- title:
--   Lemma 2 (randomization lemma): the $s$-th order nondegenerate term of the average evolution (22) is $\frac{[(q_1+\cdots+q_\kappa)\lambda]^s}{s!}\sum_{\text{pairwise different}}H_{m_1}\cdots H_{m_s}$
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian, $q_1,\dots,q_\kappa\in\mathbb R$, $\pi_1,\dots,\pi_\kappa\in\mathrm{Sym}(L)$, $\lambda\in\mathbb C$, and let $1\le s\le L$. The $s$-th order nondegenerate term of the average evolution $\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}\prod_{i=1}^\kappa\prod_{l=1}^L\exp(q_i\lambda H_{\sigma(\pi_i(l))})$ (Eq. (22)) is
--   $$\frac{[(q_1+\cdots+q_\kappa)\lambda]^s}{s!}\sum_{m_1,\dots,m_s\text{ pairwise different}}H_{m_1}\cdots H_{m_s}.$$
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: terms of the Taylor expansion (s-th order term, nondegenerate/degenerate terms, coefficients α_m) → formal word coefficients (formulaCoeff, idealCoeff, avgCoeff) evaluated at H by orderTerm / nondegTerm / degenTerm; reason: the paper expands each exponential and multiplies out word by word (proof of Lemma 2, Eq. (34)); the evaluated degree-s part is the s-th Taylor term of the entire matrix function
-- source:
--   arXiv:1805.08385v2, Lemma 2, p. 7

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Lemma 2 (randomization lemma), arXiv:1805.08385v2, p. 7, Eq. (24). For real `q_1, …, q_κ`,
`λ ∈ ℂ`, Hermitian `H_1, …, H_L`, permutations `π_1, …, π_κ ∈ Sym(L)` and a positive integer
`s ≤ L`, the `s`-th order nondegenerate term of the average evolution (22) is
`[(q_1 + ⋯ + q_κ)λ]^s / s! · ∑_{m_1, …, m_s pairwise different} H_{m_1} ⋯ H_{m_s}`. -/
theorem lemma_2_randomization {n : Type} [Fintype n] [DecidableEq n] {L κ : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian)
    (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L)) (lam : ℂ) (s : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L) :
    nondegTerm H (avgCoeff (rows q π)) lam s =
      ((((∑ i, (q i : ℂ)) * lam) ^ s) / (s ! : ℂ)) • injWordSum H s := by sorry

end RandomizedPF
