-- Prove2me | Theorems.hex_ee.hex_77.Thm_Airr_9SJV2G_CliffordOddLocaliser_central_binomial_double
-- name    : Airr_9SJV2G.CliffordOddLocaliser.central_binomial_double
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:36:51.105533+00:00
-- url     : https://prove2.me/theorems/ee77bd40-2891-51f0-9c69-ce6b5e3d5b1a
-- title:
--   Central binomial double: Exact central-binomial halving identity for ALL `r >= 1` (Theorem 6.1):
-- statement:
--   Exact central-binomial halving identity for ALL `r >= 1` (Theorem 6.1):
--       `binom(2r, r) = 2 * binom(2r - 1, r - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.central_binomial_double` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L315-L333

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.central_binomial_double (r : Nat) (hr : r ≥ 1) :
    binom (2 * r) r = 2 * binom (2 * r - 1) (r - 1) := by sorry
