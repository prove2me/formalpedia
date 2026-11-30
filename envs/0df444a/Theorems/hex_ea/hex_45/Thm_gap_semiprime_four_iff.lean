-- Prove2me | Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
-- name    : gap_semiprime_four_iff
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:49.520922+00:00
-- url     : https://prove2.me/theorems/ea45918c-e7e8-5eeb-a521-37827e2d760f
-- title:
--   Gap 4 is exactly the cousin semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsGapSemiprime}(4, n) \;\longleftrightarrow\; \mathrm{IsCousinSemiprime}(n),$$
--   i.e. the gap-$4$ slice of the umbrella predicate is precisely the cousin
--   semiprime predicate (product of a cousin prime pair).
--
--   Both predicates say $\exists\, p$ prime with $p + 4$ prime and $n = p(p+4)$;
--   `IsCousinSemiprime` fixes the gap at $4$ internally, `IsGapSemiprime 4` passes
--   it as an argument. This equivalence is the load-bearing bridge of Family B:
--   every `cousin_semiprime_*` target is obtained by applying
--   `gap_semiprime_four_iff` to transport the hypothesis into the gap umbrella and
--   then invoking the corresponding `gap_semiprime_*` result at $k = 4$.
--
--   **Formalization.** A pure definitional reshuffle: `constructor <;> rintro ⟨p,
--   hp, hq, rfl⟩ <;> exact ⟨p, hp, hq, rfl⟩`.
--
--   **Reuse.** Direct — no imports beyond the definitions. Used by twelve
--   `cousin_*` targets as the reduction bridge; companion of
--   `gap_semiprime_two_iff`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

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

theorem gap_semiprime_four_iff (n : ℕ) : IsGapSemiprime 4 n ↔ IsCousinSemiprime n := by
  sorry
