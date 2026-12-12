-- Prove2me | Theorems.hex_f3.hex_ab.Thm_Airr_9SJV2G_CliffordOddLocaliser_pauli_localiser_minimal_poly
-- name    : Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_minimal_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:20.06292+00:00
-- url     : https://prove2.me/theorems/f3ab742c-0413-53a6-b181-597c0f61f0af
-- title:
--   Pauli localiser minimal poly (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_minimal_poly` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L108-L111

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_minimal_poly :
    ∀ r c : Fin 4,
      mat4Mul (mat4Shift pauliL0 (-1)) (mat4Shift pauliL0 3) r c = GInt.zero := by sorry
