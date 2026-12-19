-- Prove2me | Theorems.hex_ea.hex_ad.Thm_PrimeGap186_kloosterman2_second_moment
-- name    : PrimeGap186.kloosterman2_second_moment
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:07:19.886482+00:00
-- url     : https://prove2.me/theorems/eaad4c03-114d-57d2-b9f3-39eb21bc28d0
-- title:
--   Exact second moment of classical Kloosterman sums
-- statement:
--   For every prime $p$, the sum of $|K_p(c)|^2$ over all $c$ in the prime field, including zero, is $p(p-1)$ for the unnormalized rank-two Kloosterman sum.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman2_correlation_bound, https://prove2.me/theorems/407ba2c0-26f7-5e06-a775-067b76233ef1 . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman2_second_moment (p : ℕ) [Fact p.Prime] :
    ∑ c : ZMod p, ‖unnormalizedKloosterman2 p c‖ ^ 2 =
      (p : ℝ) * (p - 1 : ℝ) := by sorry

end PrimeGap186
