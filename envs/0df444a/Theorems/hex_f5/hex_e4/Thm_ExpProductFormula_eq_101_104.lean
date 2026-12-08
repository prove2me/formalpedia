-- Prove2me | Theorems.hex_f5.hex_e4.Thm_ExpProductFormula_eq_101_104
-- name    : ExpProductFormula.eq_101_104
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:53.311648+00:00
-- url     : https://prove2.me/theorems/f5e43cd2-2606-5830-9f01-d48efafd940c
-- title:
--   Eqs. (101)–(104): dΦ/dx = δ_Φ/(1 − e^{−δ_Φ})(e^{−xδ_B}A + B) and the integral series for the BCH exponent Φ(x)
-- statement:
--   Let $\mathbb A$ be a complete normed real algebra, $A,B\in\mathbb A$, and $\Phi(x)=\log(e^{xA}e^{xB})$ with the logarithm's power series around $1$. There is $\varepsilon>0$ such that for all $|x|<\varepsilon$: $e^{\Phi(x)}=e^{xA}e^{xB}$ (98); $\frac{d\Phi}{dx}=\frac{\delta_\Phi}{1-e^{-\delta_\Phi}}(e^{-x\delta_B}A+B)=\frac{\delta_\Phi}{e^{\delta_\Phi}-1}(A+e^{x\delta_A}B)$ (101), the two functions evaluated at $\delta_{\Phi(x)}$ through their Bernoulli power series; $\delta_{\Phi(x)}=\log(e^{x\delta_A}e^{x\delta_B})$ (102); $\frac{d\Phi}{dx}=\sum_{k\ge0}\frac{(-1)^k}{k+1}(e^{x\delta_A}e^{x\delta_B}-1)^k(A+e^{x\delta_A}B)$, a convergent series (103); and $\Phi(x)=\sum_{k\ge0}\frac{(-1)^k}{k+1}\int_0^x(e^{t\delta_A}e^{t\delta_B}-1)^k(A+e^{t\delta_A}B)\,dt$, a convergent series (104).
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - reading: Φ(x) with e^{Φ(x)} = e^{xA}e^{xB}, range of x not stated → Φ(x) = log(e^{xA}e^{xB}) by the logarithm series, all identities for |x| < ε; reason: the logarithm, β(z) = z/(1 − e^{−z}) (radius 2π) and the series (103)–(104) converge only for small |x|; this is the natural domain of Φ
--   - encoding: δ_Φ/(1 − e^{−δ_Φ}), δ_Φ/(e^{δ_Φ} − 1) → Σ B⁺ₙ zⁿ/n! and Σ Bₙ zⁿ/n! at z = δ_{Φ(x)}; reason: Taylor series of the two functions; same operators where they converge
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (101)–(104), p. 14

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eqs. (101)–(104) (arXiv:math-ph/0506007v1, p. 14). Let `𝔸` be a complete normed real algebra,
`A, B ∈ 𝔸`, `δ_X = [X, ·]`, and `Φ(x) = log(e^{xA} e^{xB})` (Eq. (98)), the logarithm given by its
power series around `1`. There is `ε > 0` such that for every `|x| < ε`:
* `e^{Φ(x)} = e^{xA} e^{xB}` (Eq. (98));
* (Eq. (101)) `dΦ/dx = δ_Φ/(1 − e^{−δ_Φ}) (e^{−xδ_B}A + B) = δ_Φ/(e^{δ_Φ} − 1) (A + e^{xδ_A}B)`,
  with `z/(1 − e^{−z}) = ∑ B⁺ₙ zⁿ/n!` and `z/(e^z − 1) = ∑ Bₙ zⁿ/n!` evaluated at `δ_{Φ(x)}`;
* (Eq. (102)) `δ_{Φ(x)} = log(e^{xδ_A} e^{xδ_B})`;
* (Eq. (103)) `dΦ/dx = ∑_{k ≥ 0} ((−1)^k/(k+1)) (e^{xδ_A}e^{xδ_B} − 1)^k (A + e^{xδ_A}B)`
  (convergent series);
* (Eq. (104)) `Φ(x) = ∑_{k ≥ 0} ((−1)^k/(k+1)) ∫_0^x (e^{tδ_A}e^{tδ_B} − 1)^k (A + e^{tδ_A}B) dt`
  (convergent series). -/
theorem eq_101_104 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| < ε →
      exp (bchPhi A B x) = exp (x • A) * exp (x • B) ∧
      HasDerivAt (bchPhi A B)
        ((betaPlus ℝ (ad ℝ (bchPhi A B x))) (exp ((-x) • ad ℝ B) A + B)) x ∧
      HasDerivAt (bchPhi A B)
        ((betaMinus ℝ (ad ℝ (bchPhi A B x))) (A + exp (x • ad ℝ A) B)) x ∧
      ad ℝ (bchPhi A B x) = logOne ℝ (exp (x • ad ℝ A) * exp (x • ad ℝ B)) ∧
      HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) •
          ((exp (x • ad ℝ A) * exp (x • ad ℝ B) - 1) ^ k) (A + exp (x • ad ℝ A) B))
        ((betaMinus ℝ (ad ℝ (bchPhi A B x))) (A + exp (x • ad ℝ A) B)) ∧
      HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) •
          ∫ t in (0 : ℝ)..x, ((exp (t • ad ℝ A) * exp (t • ad ℝ B) - 1) ^ k) (A + exp (t • ad ℝ A) B))
        (bchPhi A B x) := by sorry

end ExpProductFormula
