-- Prove2me | Theorems.hex_fd.hex_72.Thm_Helfgott_large_sieve_weighted_core
-- name    : Helfgott.large_sieve_weighted_core
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T01:32:20.513827+00:00
-- url     : https://prove2.me/theorems/fd72052e-45df-5b2f-bb1f-ada4e614e20b
-- title:
--   Weighted large sieve (raw Mathlib form)
-- statement:
--   **Weighted (Montgomery-Vaughan) large sieve, in raw Mathlib form.**
--
--   For a finite set of points $\alpha_r$ with individual separation parameters $\delta_r>0$, and arbitrary coefficients $a(n)$ supported on $M<n\le M+N$,
--   $$\sum_{r\in s}\Big(N+\frac{3}{2\delta_r}\Big)^{-1}\Big|\sum_{M<n\le M+N}a(n)e(\alpha_r n)\Big|^2\le\sum_{M<n\le M+N}|a(n)|^2,$$
--   with $e(x)=\exp(2\pi i x)$. This is the weighted form of the large sieve used for the Type II estimates; it is stated without reference to the ternary-Goldbach development so that it can be imported into any definition environment.
-- source:
--   Helfgott, The ternary Goldbach conjecture, weighted large sieve (Montgomery-Vaughan)

import Mathlib
open Real Finset
open scoped BigOperators Classical

namespace Helfgott
theorem large_sieve_weighted_core {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry
end Helfgott
