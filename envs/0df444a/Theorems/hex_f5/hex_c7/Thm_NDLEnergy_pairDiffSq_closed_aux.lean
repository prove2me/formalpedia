-- Prove2me | Theorems.hex_f5.hex_c7.Thm_NDLEnergy_pairDiffSq_closed_aux
-- name    : NDLEnergy.pairDiffSq_closed_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:56:24.039982+00:00
-- url     : https://prove2.me/theorems/f5c7dbfe-7761-56bb-b3e8-2b544de40989
-- title:
--   Pair Diff Sq closed aux (ARR-2026-76AJ4D0BCG9N4TBM)
-- statement:
--   Formalized theorem `NDLEnergy.pairDiffSq_closed_aux` from **Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers** (`ARR-2026-76AJ4D0BCG9N4TBM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L62-L86

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.pairDiffSq_closed_aux (xs ys : List Int) :
    pairDiffSq xs ys =
      (ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys := by sorry
