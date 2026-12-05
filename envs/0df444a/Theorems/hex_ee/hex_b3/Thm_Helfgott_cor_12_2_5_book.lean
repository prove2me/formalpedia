-- Prove2me | Theorems.hex_ee.hex_b3.Thm_Helfgott_cor_12_2_5_book
-- name    : Helfgott.cor_12_2_5_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-05T10:12:13.598639+00:00
-- url     : https://prove2.me/theorems/eeb3d3e6-cbe2-5f36-ac14-b792184cd972
-- title:
--   Major-arc l2 mass bound, Corollary 12.2.5 (book normalisation)
-- statement:
--   ## Major-arc $\ell^2$ mass bound (Corollary 12.2.5)
--
--   For coefficients $a$ supported on primes $>\sqrt{x}$ and $\ell^1$, and a major-arc family
--   $\mathfrak M_{\delta_0,Q_0}$ satisfying the scale conditions,
--   $$\int_{\mathfrak M_{\delta_0,Q_0}}|S_a|^2\le
--   \frac{\log(2Q_0)+2}{\log\bigl(2\sqrt{x/(2\delta_0)}\bigr)+cE}\sum_n|a_n|^2.$$
--   This is `cor_12_2_5` of calr3/ternary-goldbach `MinorArcs/LargeSieveProof.lean`, the
--   `hH` input to `thm_13_2_1_repaired`. It supplies the major-arc mass bound in the
--   integral-to-Abel step. Its proof rests on the large-sieve / Type I-II machinery, which is
--   the deep analytic core of the external library.
-- source:
--   calr3/ternary-goldbach MinorArcs/LargeSieveProof.lean: cor_12_2_5.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

def PrimeSupportedBook (x : ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ≠ 0 → n.Prime ∧ √x < n) ∧ Summable fun n => ‖a n‖

namespace Helfgott

theorem cor_12_2_5_book {x δ₀ : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ} (ha : PrimeSupportedBook x a)
    (hQ₀ : 100000 ≤ Q₀) (hδ₀ : 1 ≤ δ₀)
    (hx : (20000 * (Q₀ : ℝ)) ^ 2 ≤ x / (2 * δ₀))
    (hρ : 2 * (Q₀ : ℝ) ≤ (2 * √(x / (2 * δ₀))) ^ (0.6 : ℝ)) :
    (∫ α in majorArcs δ₀ Q₀ x,
      ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (Real.log (2 * (Q₀ : ℝ)) + 2) / (Real.log (2 * √(x / (2 * δ₀))) + cE) *
        (∑' n, ‖a n‖ ^ 2) := by sorry

end Helfgott
