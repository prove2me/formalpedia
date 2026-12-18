-- Prove2me | Theorems.hex_de.hex_75.Thm_Helfgott_large_sieve_opt_book
-- name    : Helfgott.large_sieve_opt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T04:59:04.791976+00:00
-- url     : https://prove2.me/theorems/de7554df-3ce1-543c-9f72-ac37b5ed823d
-- title:
--   Helfgott.large_sieve_opt_book
-- statement:
--   Let $s$ be a finite set, $\alpha_r$ real numbers that are $\delta$-separated modulo $1$ ($0<\delta\le1$), $M,N$ nonnegative integers and $(a_n)$ complex numbers. Then $$\sum_{r\in s}\Big|\sum_{M<n\le M+N}a_n e(\alpha_r n)\Big|^2\le \big(N-1+\delta^{-1}\big)\sum_{M<n\le M+N}|a_n|^2 .$$ This is the large sieve inequality of Montgomery and Vaughan (Mathematika 20 (1973), Thm. 1), the analytic engine behind all the second-moment estimates for the Type II sums.

import Mathlib
import Definitions.hex_af.hex_80.Def_V2T3_Decomposition

open Real Finset MeasureTheory

namespace Helfgott

/-- **Large sieve** (Montgomery–Vaughan): for a finite set of points `α r` that are `δ`-separated
modulo `1`, `∑_r |∑_{M<n≤M+N} a(n) e(α r n)|² ≤ (N - 1 + δ⁻¹) ∑ |a(n)|²`. -/
theorem large_sieve_opt_book {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * TernaryGoldbach.e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry

end Helfgott
