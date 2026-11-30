-- Prove2me | Theorems.hex_e4.hex_aa.Thm_FoundationsML_MultiClass_rlsc_class_symmetric_code_decoding_equals_ova
-- name    : FoundationsML.MultiClass.rlsc_class_symmetric_code_decoding_equals_ova
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:58.732067+00:00
-- url     : https://prove2.me/theorems/e4aa3f57-bbb3-57fa-915e-44b10230572c
-- title:
--   RLSC with a class-symmetric $\pm1$ code: linear recombination of one-vs-all solutions, and square-loss decoding $=$ one-vs-all argmax (Rifkin–Klautau, Sec. 5)
-- statement:
--   This is the reduction of Rifkin and Klautau (Section 5) showing that, for regularized least-squares classification (RLSC), decoding a class-symmetric $\pm1$ output code gives the same predictions as one-vs-all.
--
--   1. **Linearity of RLSC in the labels.** Let $A$ be an $\ell\times\ell$ real matrix (in the paper, $A=K+\lambda\ell I$) and suppose $Ac^i=y^i$ for $i=1,\dots,N$, where $y^i$ is the one-vs-all label vector of class $i$. For any coefficients $m_1,\dots,m_N$,
--   $$
--   A\Big(\sum_{i=1}^N m_i c^i\Big)=\sum_{i=1}^N m_i y^i ,
--   $$
--   so the RLSC solution for a right-hand side that assigns the value $m_i$ to every point of class $i$ is $\sum_i m_i c^i$, obtained without solving a new system. In particular the binary scorer of column $i$ of a code matrix $M$ is $h_i=\sum_j M_{ji}f^j$, where $f^1,\dots,f^N$ are the one-vs-all scorers.
--
--   2. **Square-loss decoding equals one-vs-all.** Let $M\in\{-1,+1\}^{N\times F}$ be a coding matrix with pairwise distinct rows which is class-symmetric: there is $\kappa\in\mathbb R$ with $\sum_{i=1}^F M_{ri}M_{ji}=\kappa$ for all $r\ne j$. For any one-vs-all outputs $f\in\mathbb R^N$, put $h_i=\sum_j M_{ji}f_j$. Then for all classes $r,r'$,
--   $$
--   \sum_{i=1}^F\big(1-M_{ri}h_i\big)^2\le\sum_{i=1}^F\big(1-M_{r'i}h_i\big)^2
--   \iff f_{r'}\le f_r .
--   $$
--   Hence minimizing the square-loss decoding $\sum_i L(M_{ri}h_i)$, $L(z)=(1-z)^2$, over $r$ selects exactly the classes maximizing $f_r$, i.e. the one-vs-all prediction.
--
--   In the paper's notation $D^*=-\kappa$, and the hypothesis "no identical rows" is what yields $D^*>-F$, i.e. $\kappa<F$. The OVA and COMPLETE schemes are class-symmetric. The result explains why, with RLSC as the binary learner, every class-symmetric zero-free code performs identically to one-vs-all.
-- source:
--   Rifkin and Klautau, In Defense of One-Vs-All Classification, JMLR 5 (2004) 101-141, https://www.jmlr.org/papers/volume5/rifkin04a/rifkin04a.pdf, Section 5, pp. 131-132: linear combination c = sum_i c^i m_i of the RLSC solutions (K + lambda l I) c^i = y^i, Equation (2), definition of class-symmetric coding matrices and the conclusion f(x) = argmax_r f^r(x) assuming no identical rows

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem rlsc_class_symmetric_code_decoding_equals_ova :
    -- (a) RLSC is linear in the labels: solutions for the class indicator right-hand sides combine
    (∀ {ℓ N : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (c y : Fin N → Fin ℓ → ℝ) (m : Fin N → ℝ),
      (∀ i, A.mulVec (c i) = y i) → A.mulVec (∑ i, m i • c i) = ∑ i, m i • y i) ∧
    -- (b) square-loss decoding with a class-symmetric code without zero entries ranks classes as
    -- one-vs-all
    (∀ {N F : ℕ} (M : Fin N → Fin F → ℝ) (κ : ℝ) (f : Fin N → ℝ),
      (∀ r i, M r i = 1 ∨ M r i = -1) →
      (∀ r j, r ≠ j → M r ≠ M j) →
      (∀ r j, r ≠ j → ∑ i, M r i * M j i = κ) →
      ∀ r r', ∑ i, (1 - M r i * ∑ j, M j i * f j) ^ 2 ≤ ∑ i, (1 - M r' i * ∑ j, M j i * f j) ^ 2 ↔
        f r' ≤ f r) := by sorry

end FoundationsML.MultiClass
