-- Prove2me | Theorems.hex_e3.hex_c9.Thm_PrimeGap186_kloosterman3_through_59
-- name    : PrimeGap186.kloosterman3_through_59
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:36:08.820953+00:00
-- url     : https://prove2.me/theorems/e3c9d567-8548-5744-967f-a2615607fe05
-- title:
--   Rank-three Kloosterman bound through 59 via fourth moments
-- statement:
--   For any prime $p\le 59$ and any nonzero $c$ in the prime field, the normalized rank-three Kloosterman sum in PrimeGaps186Defs has absolute value at most three.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman3_bound, https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_through_59 (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 59) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by sorry

end PrimeGap186
