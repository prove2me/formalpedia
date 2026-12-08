-- Prove2me | Theorems.hex_ef.hex_92.Thm_ExpProductFormula_eq_97
-- name    : ExpProductFormula.eq_97
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:39.124628+00:00
-- url     : https://prove2.me/theorems/ef92914c-215e-54ab-a7f0-43af6bc97d56
-- title:
--   Eq. (97): de^A/dA = (e^A − e^{A−δ_A})/δ_A = e^A (1 − e^{−δ_A})/δ_A
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$ and $A\in\mathbb A$. (a) The exponential has Fréchet derivative $e^A\frac{1-e^{-\delta_A}}{\delta_A}=L_{e^A}\sum_{k\ge0}\frac{(-\delta_A)^k}{(k+1)!}$ at $A$; (b) $\delta_A$ times this derivative equals $e^{L_A}-e^{L_A-\delta_A}$ (the middle form $(e^A-e^{A-\delta_A})/\delta_A$).
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; derivatives are 𝕜-Fréchet derivatives
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - encoding: (1 − e^{−δ_A})/δ_A → the entire power series Σ_k (−δ_A)^k/(k+1)!; reason: the quotient of entire functions is entire; same operator
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (97), p. 13

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eq. (97) (arXiv:math-ph/0506007v1, p. 13). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`, `L_X` left multiplication and `δ_A = [A, ·]`. The operator differential of the
exponential is `de^A/dA = (e^A − e^{A−δ_A})/δ_A = e^A (1 − e^{−δ_A})/δ_A`:
(a) `exp` has Fréchet derivative `L_{e^A} ∑_{k ≥ 0} (−δ_A)^k/(k+1)!` at `A` (the power series of
the entire function `(1 − e^{−z})/z` at `z = δ_A`);
(b) `δ_A` times this derivative is `e^{L_A} − e^{L_A − δ_A}` (the middle form of (97)). -/
theorem eq_97 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    HasFDerivAt (exp : 𝔸 → 𝔸)
      (lmul 𝕜 (exp A) *
        ∑' k : ℕ, ((-1 : 𝕜) ^ k / ((k + 1).factorial : 𝕜)) • ad 𝕜 A ^ k) A ∧
    ad 𝕜 A * (lmul 𝕜 (exp A) *
        ∑' k : ℕ, ((-1 : 𝕜) ^ k / ((k + 1).factorial : 𝕜)) • ad 𝕜 A ^ k) =
      exp (lmul 𝕜 A) - exp (lmul 𝕜 A - ad 𝕜 A) := by sorry

end ExpProductFormula
