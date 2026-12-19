-- Prove2me | Theorems.hex_f7.hex_df.Thm_PrimeGap186_trial_packed_digit
-- name    : PrimeGap186.trial_packed_digit
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:53:52.781234+00:00
-- url     : https://prove2.me/theorems/f7dfb7c6-a7fd-5ead-92cc-93351f6aab9c
-- title:
--   Extracting a packed digit with a global mass bound
-- statement:
--   For any finite collection of natural weights assigned to arbitrary exponents, if their total is less than the base, extracting a digit of the packed sum returns exactly the total weight assigned to that exponent. Repeated exponents are allowed.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_packed_digit {ι : Type} (s : Finset ι) (B r : ℕ) (c d : ι → ℕ)
    (h : ∑ i ∈ s, c i < B) :
    (∑ i ∈ s, c i * B^(d i)) / B^r % B = ∑ i ∈ s, if d i = r then c i else 0 := by sorry

end PrimeGap186
