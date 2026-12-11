-- Prove2me | Theorems.hex_df.hex_02.Thm_CommutatorMagic_dyson_denominator_strict_ordering
-- name    : CommutatorMagic.dyson_denominator_strict_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:30:38.562682+00:00
-- url     : https://prove2.me/theorems/df02eafc-c111-501f-be2d-088e328fe805
-- title:
--   Dyson denominator strict ordering: Theorem 7: Strict Dyson monotonicity for every factor k <= m:
-- statement:
--   Theorem 7: Strict Dyson monotonicity for every factor k <= m:
--       cleared denominators 2(m-k) < 2(m-k)+1 < 2(m-k)+2 < 2(m-k)+4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.dyson_denominator_strict_ordering` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L78-L84

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.dyson_denominator_strict_ordering (m k : Nat) :
    2 * (m - k) < 2 * (m - k) + 1 ∧
    2 * (m - k) + 1 < 2 * (m - k) + 2 ∧
    2 * (m - k) + 2 < 2 * (m - k) + 4 := by sorry
