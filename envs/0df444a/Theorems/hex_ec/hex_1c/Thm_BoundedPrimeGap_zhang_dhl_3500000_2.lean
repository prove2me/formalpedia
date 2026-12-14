-- Prove2me | Theorems.hex_ec.hex_1c.Thm_BoundedPrimeGap_zhang_dhl_3500000_2
-- name    : BoundedPrimeGap.zhang_dhl_3500000_2
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T06:42:07.711479+00:00
-- url     : https://prove2.me/theorems/ec1cc06f-2cec-531d-a5c5-3868961808ba
-- title:
--   Zhang's theorem: DHL[$3{,}500{,}000$, 2]
-- statement:
--   Zhang's Theorem 1 in its $\mathrm{DHL}$ form: every admissible $3\,500\,000$-tuple of offsets has infinitely many translates $n+h_1,\dots,n+h_{3\,500\,000}$ containing at least two primes. It follows from the strict second-moment inequality (`zhang_second_moment_gt`) together with the platform-proved GPY extraction theorem $gpy\_exists\_two\_primes\_of\_secondMoment\_gt$, by letting $x$ grow.
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, Theorem 1

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
open Filter BoundedPrimeGap

namespace BoundedPrimeGap

theorem zhang_dhl_3500000_2 : DHL 3500000 2 := by
  sorry

end BoundedPrimeGap
