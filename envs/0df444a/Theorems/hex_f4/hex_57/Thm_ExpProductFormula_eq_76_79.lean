-- Prove2me | Theorems.hex_f4.hex_57.Thm_ExpProductFormula_eq_76_79
-- name    : ExpProductFormula.eq_76_79
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:23.912294+00:00
-- url     : https://prove2.me/theorems/f45742fc-badb-53f8-b3aa-8cf99e1a9c34
-- title:
--   Eqs. (76)–(79): linearity of δ, [A^m, δ_{A^n}] = 0 for all integers m, n, and [f(A), δ_{g(A)}] = 0 for analytic f, g
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$. (a) $\delta_{aX+bY}=a\delta_X+b\delta_Y$ for all scalars $a,b$ and $X,Y$ (76). (b) $[A^m,\delta_{A^n}]=0$, i.e. $L_{A^m}\delta_{A^n}=\delta_{A^n}L_{A^m}$, for all $m,n\ge0$, and for an invertible $A$ for all integers $m,n$ (77)–(78). (c) $[f(A),\delta_{g(A)}]=0$ for $f(A)=\sum a_nA^n$, $g(A)=\sum b_nA^n$ whose series converge (79)–(80).
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; linearity (76) is over the c-numbers 𝕜
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - reading: "any integers m and n" (78) → m, n ∈ ℕ for every A, and m, n ∈ ℤ for a unit A; reason: negative powers exist only for invertible A
--   - generalization: analytic f, g given by the Taylor expansion (80) → any coefficient sequences whose series Σ aₙAⁿ, Σ bₙAⁿ converge at A; reason: convergence at A is all (79) needs (limits of the polynomial case); it covers every analytic f, g with radius > ‖A‖
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (76)–(79), p. 12

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

namespace ExpProductFormula

/-- Eqs. (76)–(79) (arXiv:math-ph/0506007v1, p. 12). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`; hyperoperators are continuous linear maps `𝔸 →L[𝕜] 𝔸` with composition as
product, `L_X` is left multiplication by `X` (the bare operator `X` inside a hyperoperator
expression) and `δ_X = [X, ·]`.
(a) (Eq. (76)) Linearity: `δ_{aX+bY} = aδ_X + bδ_Y` for all c-numbers `a, b` and all `X, Y`.
(b) (Eqs. (77)–(78)) `[A^m, δ_{A^n}] = 0` for all `m, n ≥ 0`, and for an invertible `A` for all
integers `m, n`.
(c) (Eqs. (79)–(80)) `[f(A), δ_{g(A)}] = 0` for analytic `f(A) = ∑ aₙAⁿ`, `g(A) = ∑ bₙAⁿ` whose
Taylor series converge at `A`. -/
theorem eq_76_79 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    (∀ (a b : 𝕜) (X Y : 𝔸), ad 𝕜 (a • X + b • Y) = a • ad 𝕜 X + b • ad 𝕜 Y) ∧
    (∀ m n : ℕ, lmul 𝕜 (A ^ m) * ad 𝕜 (A ^ n) = ad 𝕜 (A ^ n) * lmul 𝕜 (A ^ m)) ∧
    (∀ (u : 𝔸ˣ) (m n : ℤ),
      lmul 𝕜 ((u ^ m : 𝔸ˣ) : 𝔸) * ad 𝕜 ((u ^ n : 𝔸ˣ) : 𝔸) =
        ad 𝕜 ((u ^ n : 𝔸ˣ) : 𝔸) * lmul 𝕜 ((u ^ m : 𝔸ˣ) : 𝔸)) ∧
    ∀ a b : ℕ → 𝕜, Summable (fun n => a n • A ^ n) → Summable (fun n => b n • A ^ n) →
      lmul 𝕜 (powSeries 𝕜 a A) * ad 𝕜 (powSeries 𝕜 b A) =
        ad 𝕜 (powSeries 𝕜 b A) * lmul 𝕜 (powSeries 𝕜 a A) := by sorry

end ExpProductFormula
