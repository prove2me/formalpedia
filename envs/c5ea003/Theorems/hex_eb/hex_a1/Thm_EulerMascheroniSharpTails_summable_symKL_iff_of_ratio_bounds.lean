-- Prove2me | Theorems.hex_eb.hex_a1.Thm_EulerMascheroniSharpTails_summable_symKL_iff_of_ratio_bounds
-- name    : EulerMascheroniSharpTails.summable_symKL_iff_of_ratio_bounds
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:48:42.446082+00:00
-- url     : https://prove2.me/theorems/eba11059-0cf4-45da-a5e2-c8dcec26689b
-- title:
--   Exact summability criterion for a chain of positive rates.
-- statement:
--   **Exact summability criterion for a chain of positive rates.** If the successive
--   ratios of a chain of positive rates stay in a fixed interval `[c, C]` with `c > 0`, then
--   the symmetrized adjacent divergences are summable *iff* the squared ratio deviations
--   `(ρₙ - 1)²` are summable.  In particular summability is a statement purely about how fast
--   the ratios approach `1`.
--
--   ```lean
--   theorem EulerMascheroniSharpTails.summable_symKL_iff_of_ratio_bounds(rate : ℕ → ℝ) (hpos : ∀ n, 0 < rate n)
--       (c C : ℝ) (hc : 0 < c) (hlb : ∀ n, c ≤ rate (n + 1) / rate n)
--       (hub : ∀ n, rate (n + 1) / rate n ≤ C) :
--       Summable (fun n => symKL (rate n) (rate (n + 1))) ↔
--         Summable (fun n => (rate (n + 1) / rate n - 1) ^ 2) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/EulerMascheroniSharpTails.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/EulerMascheroniSharpTails.lean#L489

-- Thm stub generated from Novelty/EulerMascheroniSharpTails.lean
import Mathlib
import Definitions.hex_55.hex_58.Def_Novelty_EulerMascheroniInformationBridge
import Definitions.hex_d5.hex_c9.Def_Novelty_EulerMascheroniSharpTails
/-
# Sharp two-sided summand asymptotics and quantitative tails for `γ`

This file continues the research thread on the Euler–Mascheroni constant that was
started in `Novelty/EulerMascheroniInformationBridge.lean`, where `γ` was realised
as the accumulated Kullback–Leibler divergence

  `γ = ∑ k, D(Exp(k+1) ‖ Exp(k+2))`,   `gammaTerm k = 1/(k+1) - log((k+2)/(k+1))`.

We prove here the four "future directions" that were left open there.

## Main results

* `gammaTerm_lower_bound` / `gammaTerm_upper_bound` — the *purely rational squeeze*
  `1/(2(k+2)^2) ≤ gammaTerm k ≤ 1/(2(k+1)^2)`, together with the sharper
  `gammaTerm_ge_tele : 1/(2(k+1)(k+2)) ≤ gammaTerm k`.
* `remainder_pos` and `remainder_le_inv_two_mul` — for `1 ≤ n`,
  `0 < γ - eulerMascheroniSeq n ≤ 1/(2n)`.
* `accelerated`, `abs_accelerated_error_le` — the midpoint-corrected sequence
  `accelerated n = eulerMascheroniSeq n + 1/(2(n+1))` satisfies the *explicit*
  `O(n⁻²)` bound `|γ - accelerated n| ≤ 1/(12(n+1)^2)` for **every** `n : ℕ`
  (no threshold is needed), and in fact `accelerated n ≤ γ`.
* `symKL_eq_sq_div` — the symmetrized divergence identity `D(a‖b)+D(b‖a) = (a-b)²/(ab)`,
  `summable_symKL_iff_of_ratio_bounds` — an exact summability criterion for chains of
  positive rates with bounded ratios, and its two test cases
  `hasSum_symKL_linear_rates` (polynomial rates: convergent, with sum exactly `1`)
  and `not_summable_symKL_geometric_rates` (geometric rates: always divergent).

## Method

Everything rests on two calculus lemmas for the *logarithmic ratio*
`Λ z = log(1+z) - log(1-z)` on `[0,1)`:

  `2z + 2z³/3 ≤ Λ z ≤ 2z/(1-z²)`,

each proved by exhibiting the derivative of the difference as an explicitly
nonnegative rational function (`4z⁴/(1-z²)` resp. `4z²/(1-z²)²`).  Substituting
`z = 1/(2m+1)` turns these into the two-sided rational estimate

  `2/(2m+1) + 2/(3(2m+1)³) ≤ log((m+1)/m) ≤ (2m+1)/(2m(m+1))`,

which is exactly what is needed to sandwich `gammaTerm` between two *telescoping*
sequences.  The upper telescoping sequence is the midpoint-corrected
`F m = 1/(2m) + 1/(12m²)`; the constant `1/12` is the classical Euler–Maclaurin
coefficient and the resulting bound is asymptotically sharp.
-/

open Real Filter Finset Topology
open EulerMascheroniInformationBridge

open EulerMascheroniSharpTails

/-! ## 1. Two calculus estimates for the logarithmic ratio -/




/-! ## 2. Rational two-sided bounds for `log((m+1)/m)` -/



/-! ## 3. Sharp two-sided bounds for the summands -/





/-! ## 4. Telescoping comparison series -/






/-! ## 5. The tail `γ - eulerMascheroniSeq n` -/








/-! ## 6. Quantitative remainder and midpoint acceleration -/






/-! ## 7. Symmetrized information tail (Future direction 4) -/

theorem EulerMascheroniSharpTails.summable_symKL_iff_of_ratio_bounds(rate : ℕ → ℝ) (hpos : ∀ n, 0 < rate n)
    (c C : ℝ) (hc : 0 < c) (hlb : ∀ n, c ≤ rate (n + 1) / rate n)
    (hub : ∀ n, rate (n + 1) / rate n ≤ C) :
    Summable (fun n => symKL (rate n) (rate (n + 1))) ↔
      Summable (fun n => (rate (n + 1) / rate n - 1) ^ 2) := by sorry
