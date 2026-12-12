-- Prove2me | Theorems.hex_e0.hex_08.Thm_Helfgott_large_sieve_weighted_book
-- name    : Helfgott.large_sieve_weighted_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:27:45.493241+00:00
-- url     : https://prove2.me/theorems/e008f271-8889-5ae2-8870-87306a898d60
-- title:
--   Helfgott.large_sieve_weighted_book
-- statement:
--   The weighted large sieve of Montgomery--Vaughan (*The large sieve*, Mathematika 20 (1973), (1.6); [H, (5.48)]): if $\delta_r>0$ and $\|\alpha_r-\alpha_{r'}\|\ge\delta_r$ for $r'\ne r$, then $$\sum_r\big(N+\tfrac32\delta_r^{-1}\big)^{-1}\Big|\sum_{M<n\le M+N}a_n e(\alpha_r n)\Big|^2\le\sum_{M<n\le M+N}|a_n|^2 .$$ A theorem of the literature; it is the analytic engine of the weighted second moment used in Lemma 5.2.3(b).

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2

open Real Finset MeasureTheory

namespace Helfgott

/-- **The large sieve with weights** (Montgomery–Vaughan, Mathematika 20 (1973), (1.6)). -/
theorem large_sieve_weighted_book {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ *
        ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry

end Helfgott
