-- Prove2me | Theorems.hex_f0.hex_4c.Thm_GraverBound_graver_decomp_sup
-- name    : GraverBound.graver_decomp_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:53:31.53964+00:00
-- url     : https://prove2.me/theorems/f04c1fa4-a9b0-58c6-b98d-a8d3a1ae5b45
-- title:
--   Graver complexity bound $(2m\Delta+1)^m$: conformal decomposition of kernel elements
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ be an integer matrix whose entries satisfy $|A_{ij}|\le\Delta$. Every integral kernel element $x\in\mathbb Z^n$ with $Ax=0$ can be written as a finite sum
--
--   $$x=g_1+\cdots+g_\ell$$
--
--   of integral kernel elements $g_i$ that are *conformal* to $x$ and have small entries. Conformal means that $g_i$ has the same sign pattern as $x$ and lies coordinatewise below it in absolute value: $g_{i,j}x_j\ge 0$ and $|g_{i,j}|\le|x_j|$ for all $j$. Small entries means
--
--   $$\|g_i\|_\infty\le(2m\Delta+1)^m.$$
--
--   The Graver basis elements of $A$ give such a decomposition, and the bound is the Eisenbrand–Hunkenschröder–Klein bound on their size, obtained from the Steinitz lemma. The bound depends only on the number of rows $m$ and on $\Delta$, not on the number of columns. This is the basic input for proximity and augmentation arguments in block-structured integer programming.
--
--   **Formalization Note** The row and column index types are arbitrary finite types, and $m$ is the cardinality of the row type. The decomposition is a `List` of vectors whose sum is $x$. The statement bounds each summand in the sup norm only. The proof in fact gives the $\ell_1$ bound, which is stronger.
-- source:
--   F. Eisenbrand, C. Hunkenschröder, K.-M. Klein, Faster algorithms for integer programs with block structure, ICALP 2018, LIPIcs 49 (Lemma 2: ℓ1-Graver complexity of A ∈ {−Δ..Δ}^{m×n} is at most (2mΔ+1)^m); as cited in K. Ligthart, arXiv 2606.30330, p. 6 (reference [19]), used in the proof of Corollary 12.

import Mathlib

open Matrix

namespace GraverBound

theorem graver_decomp_sup {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * x j ∧ |g j| ≤ |x j|) ∧
        ∀ j, |g j| ≤ (((2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ : ℕ) : ℤ)) ∧
      gs.sum = x := by sorry

end GraverBound
