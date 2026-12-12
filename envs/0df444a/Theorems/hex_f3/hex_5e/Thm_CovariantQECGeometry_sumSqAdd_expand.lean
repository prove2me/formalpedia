-- Prove2me | Theorems.hex_f3.hex_5e.Thm_CovariantQECGeometry_sumSqAdd_expand
-- name    : CovariantQECGeometry.sumSqAdd_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:47:59.015573+00:00
-- url     : https://prove2.me/theorems/f35e1e25-64fb-5567-a960-d1f050f8c3a6
-- title:
--   Sum Sq Add expand (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.sumSqAdd_expand` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L71-L77

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.sumSqAdd_expand :
    ∀ xs : List (Int × Int), sumSqAdd xs = sumSqFst xs + sumSqSnd xs + 2 * sumProd xs := by sorry
