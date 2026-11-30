-- Prove2me | Theorems.hex_f8.hex_57.Thm_cousin_semiprime_first_examples
-- name    : cousin_semiprime_first_examples
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:40.489809+00:00
-- url     : https://prove2.me/theorems/f8578850-eff9-5f0e-b99b-36ac914c485d
-- title:
--   The first four cousin semiprimes
-- statement:
--   $$\mathrm{IsCousinSemiprime}(21) \ \land\ \mathrm{IsCousinSemiprime}(77) \ \land\ \mathrm{IsCousinSemiprime}(221) \ \land\ \mathrm{IsCousinSemiprime}(437).$$
--
--   The four smallest members of the cousin family, with their pairs:
--   $$21 = 3 \cdot 7, \qquad 77 = 7 \cdot 11, \qquad 221 = 13 \cdot 17, \qquad 437 = 19 \cdot 23 .$$
--   Each is a product of a cousin pair — the upper prime is the lower one plus
--   $4$ — and the pairs $(3,7)$ and $(7,11)$ overlap in the hinge prime $7$ (the
--   exception in `cousin_semiprime_gcd`). Scanning the primes, the candidates
--   $5, 11, 17, 23, 29, 31$ all fail ($9, 15, 21, 27, 33, 35$ are composite), so
--   the fifth member is
--   $$37 \cdot 41 = 1517 ,$$
--   followed by $43 \cdot 47 = 2021$ and $67 \cdot 71 = 4757$. The four
--   certified here are $21, 77, 221, 437$.
--
--   **Formalization.** Four explicit witnesses, each packaged as
--   `⟨p, by norm_num, by norm_num, by norm_num⟩` with $p = 3, 7, 13, 19$
--   respectively: `norm_num` checks the two primality side conditions and the
--   product identity.
--
--   **Reuse.** Direct — no imports beyond the definitions. Provides the concrete
--   values behind `cousin_semiprime_ge_21` (sharpness) and
--   `cousin_semiprime_gcd` (the $\{21,77\}$ exception).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem cousin_semiprime_first_examples :
    IsCousinSemiprime 21 ∧ IsCousinSemiprime 77 ∧
      IsCousinSemiprime 221 ∧ IsCousinSemiprime 437 := by
  sorry
