-- Prove2me | Theorems.hex_e5.hex_f7.Thm_SymBoolFunc_exists_trimmed_hankel_rank
-- name    : SymBoolFunc.exists_trimmed_hankel_rank
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.338202+00:00
-- url     : https://prove2.me/theorems/e5f791f3-b4b1-5e85-857c-3c70e20b85d1
-- title:
--   Symmetric trimming of a word with vanishing Hankel determinants (determinant part of Lemma 4.4)
-- statement:
--   Let $K$ be a field and $x_0,x_1,\dots$ a sequence in $K$; only the word $x_0,\dots,x_{L-1}$ matters. For integers $k,d\ge0$ write
--   $$\mathcal H_d(k)=\det\bigl(x_{k+i+j}\bigr)_{0\le i,j<d}\qquad(\mathcal H_0(k)=1).$$
--   Let $D,L\ge0$ be integers with $L\ge 2D+1$, and suppose that every order-$D$ Hankel determinant on the word vanishes:
--   $$\mathcal H_D(k)=0\qquad\text{for all }k\ge0\text{ with }k+2D\le L+1 .$$
--   Then there is an integer $t$ with $0\le t<D$ such that, on the trimmed word $x_t,\dots,x_{L-t-1}$, one of the following holds:
--   1. $x_k=0$ for all $t\le k<L-t$; or
--   2. there is an integer $d$ with $0<d$ and $d+t<D$ such that $\mathcal H_d(k)\ne0$ for all $k\ge t$ with $k+2d\le L-t+1$, and $\mathcal H_{d+1}(k)=0$ for all $k\ge t$ with $k+2(d+1)\le L-t+1$.
--
--   In words: after deleting the same number $t\le D-1$ of symbols at both ends, the remaining word is zero, or all its consecutive order-$d$ Hankel minors are nonzero while all its order-$(d+1)$ minors vanish. This is the determinant part of the symmetric trimming lemma (Lemma 4.4); for a word of signs the first alternative is impossible, and the second yields a regular minimal monic recurrence of order $d<D$ on a centered block, which is how the central recurrence of Theorem 4.1 is extracted.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.5, Lemma 4.4 (determinant part of the proof); auxiliary to Theorem 4.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/HankelTrimming.lean#L71-L119

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank

namespace SymBoolFunc

variable {K : Type*} [Field K]

theorem exists_trimmed_hankel_rank (x : ℕ → K) (D L : ℕ) (hL : 2 * D + 1 ≤ L)
    (hzero : ∀ k, k + 2 * D ≤ L + 1 → hankelDet x k D = 0) :
    ∃ t, t < D ∧
      ((∀ k, t ≤ k → k < L - t → x k = 0) ∨
        ∃ d, 0 < d ∧ d + t < D ∧
          (∀ k, t ≤ k → k + 2 * d ≤ L - t + 1 → hankelDet x k d ≠ 0) ∧
          (∀ k, t ≤ k → k + 2 * (d + 1) ≤ L - t + 1 → hankelDet x k (d + 1) = 0)) := by sorry

end SymBoolFunc
