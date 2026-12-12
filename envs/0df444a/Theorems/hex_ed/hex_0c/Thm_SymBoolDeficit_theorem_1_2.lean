-- Prove2me | Theorems.hex_ed.hex_0c.Thm_SymBoolDeficit_theorem_1_2
-- name    : SymBoolDeficit.theorem_1_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T18:36:41.947853+00:00
-- url     : https://prove2.me/theorems/ed0c313b-feeb-5424-8daf-a509e8c0e722
-- title:
--   Theorem 1.2: $\Delta(n)\le Cn^{1/3}(\log n)^{2/3}$
-- statement:
--   For a nonconstant profile $F:\{0,\ldots,n\}\to\{0,1\}$ let $q_F$ be the polynomial of degree at most $n$ interpolating $F$ on $\{0,\ldots,n\}$, let $\delta(F)=n-\deg q_F$ be its degree deficit, and let $\Delta(n)$ be the largest deficit of a nonconstant profile on $n$ variables. Equivalently (Lemma 3.1), $n-\Delta(n)$ is the least exact real degree of a nonconstant symmetric Boolean function on $n$ variables.
--
--   **Theorem.** There is an absolute constant $C>0$ such that, for every positive integer $n$,
--   $$\Delta(n)\le C\,n^{1/3}(\log n)^{2/3}.$$
--
--   This is the main result of the paper. It improves the bound $\Delta(n)=O(n^{0.525})$ that the prime-gap argument of von zur Gathen and Roche gives with the Baker–Harman–Pintz theorem. Every nonconstant symmetric Boolean function on $n$ variables therefore has exact real degree at least $n-O(n^{1/3}(\log n)^{2/3})$.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1.1, Theorem 1.2

import Mathlib
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile

namespace SymBoolDeficit
theorem theorem_1_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxDeficit n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by sorry
end SymBoolDeficit
