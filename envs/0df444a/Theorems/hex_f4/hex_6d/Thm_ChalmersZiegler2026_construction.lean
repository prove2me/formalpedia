-- Prove2me | Theorems.hex_f4.hex_6d.Thm_ChalmersZiegler2026_construction
-- name    : ChalmersZiegler2026.construction
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-16T11:43:23.459485+00:00
-- url     : https://prove2.me/theorems/f46dc1f6-f0de-5977-9e61-f5a77314f045
-- title:
--   Proposition 2.1 (Construction): character weights with $S \ge 4rCd_0$
-- statement:
--   This is Proposition 2.1 (Construction) of Chalmers and Ziegler.
--
--   Let $V=\mathbb F_2^n$ be the binary vector space with $N=|V|=2^n$ elements. Identify $V$ with its dual through the dot product, and for $b\in V$ write $\chi_b(x)=(-1)^{b\cdot x}$ for the corresponding character. For any function $g$ on $V$ and two points $x,y$ write $\Delta g=g(x)-g(y)$.
--
--   For every integer $r\ge1$ there exist $n\ge0$, a dimension $d_0\ge1$, an integer $C>0$, a map $f_0\colon V\to\mathbb R^{d_0}$ and nonnegative integer weights $(e_b)_{b\in V}$ such that
--
--   1. $e_0=0$, and every nonzero $e_b$ divides $C$;
--   2. for all $x,y\in V$,
--   $$\|f_0(x)-f_0(y)\|_1=\sum_{b\in V}e_b\,(\Delta\chi_b)^2;$$
--   3. $N\ge4r$ and the total weight $S=\sum_{b\in V}e_b$ satisfies
--   $$S\ge4rCd_0.$$
--
--   The proposition produces an $\ell_1$ embedding of a weighted character metric in which each coordinate carries, on average, at least $4r$ times the maximal admissible weight $C$ of a single character. Together with the equalisation step (Proposition 2.2) it yields Theorem 1.1: $rd+1$ equilateral points in $\ell_1^d$.
--
--   **Formalization Note** $V$ is `Fin n → ZMod 2`, the character is `binChar b x`, the $\ell_1$ distance is `l1dist`, and $\|f_0(x)-f_0(y)\|_1$ is `l1dist (f₀ x) (f₀ y)` with $f_0$ valued in `Fin d₀ → ℝ`. The weights are natural numbers; the divisibility condition is stated for the nonzero weights only.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), https://arxiv.org/abs/2612.20038, Section 2, Proposition 2.1 (Construction), proved in Section 3.

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026

theorem construction (r : ℕ) (hr : 1 ≤ r) :
    ∃ n d₀ C : ℕ, 0 < C ∧ 1 ≤ d₀ ∧ 4 * r ≤ 2 ^ n ∧
      ∃ f₀ : (Fin n → ZMod 2) → (Fin d₀ → ℝ), ∃ e : (Fin n → ZMod 2) → ℕ,
        e 0 = 0 ∧ (∀ b, e b ≠ 0 → e b ∣ C) ∧
        (∀ x y, l1dist (f₀ x) (f₀ y) = ∑ b, (e b : ℝ) * (binChar b x - binChar b y) ^ 2) ∧
        4 * r * C * d₀ ≤ ∑ b, e b := by
  sorry

end ChalmersZiegler2026
