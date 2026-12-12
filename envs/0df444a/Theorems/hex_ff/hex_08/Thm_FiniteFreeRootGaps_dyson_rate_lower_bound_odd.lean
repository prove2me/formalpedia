-- Prove2me | Theorems.hex_ff.hex_08.Thm_FiniteFreeRootGaps_dyson_rate_lower_bound_odd
-- name    : FiniteFreeRootGaps.dyson_rate_lower_bound_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:13:13.743786+00:00
-- url     : https://prove2.me/theorems/ff084daa-d839-5ef2-90a4-83d7f7e834fe
-- title:
--   Dyson rate lower bound odd: Theorem 4(c): Odd-parity sharper Dyson expansion bound:
-- statement:
--   Theorem 4(c): Odd-parity sharper Dyson expansion bound:
--       When L + R + 2 = 2*m + 1 is odd, |L - R| >= 1, so
--       4 * (L + 1) * (R + 1) <= (2*m + 1)^2 - 1, giving 1/(L+1) + 1/(R+1) >= 4*d / (d^2 - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.dyson_rate_lower_bound_odd` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L522-L550

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.dyson_rate_lower_bound_odd (L R m : Nat) (hodd : L + R + 2 = 2 * m + 1) :
    4 * ((L + 1) * (R + 1)) + 1 ≤ (2 * m + 1) * (2 * m + 1) := by sorry
