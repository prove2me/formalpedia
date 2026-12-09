-- Prove2me | Theorems.hex_de.hex_8b.Thm_Helfgott_PolyDatum_zero_count_book
-- name    : Helfgott.PolyDatum_zero_count_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:04:17.761161+00:00
-- url     : https://prove2.me/theorems/de8bd753-973c-5510-9f04-52deac755be1
-- title:
--   Jensen's bound on the number of zeros of a PolyDatum near the line re = 2
-- statement:
--   For an entire $f$ satisfying $\mathrm{PolyDatum}(f,B,\kappa)$ and any real $T$, $r$ with $0<r<10$, the weighted number of zeros of $f$ in the disc $|u-(2+iT)|\le r$, counted with multiplicity, is at most $\log(B(T)/0.355)/\log(10/r)$.
-- source:
--   [H] Lemma 9.1.4 (Jensen); TernaryGoldbach.Explicit.ZeroSumGen.zero_count_polyG

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
open Complex Metric
open scoped Real

namespace Helfgott

theorem PolyDatum_zero_count_book {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) (T : ℝ)
    {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log (10 / r) := by sorry

end Helfgott
