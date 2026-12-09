-- Prove2me | Theorems.hex_e5.hex_8f.Thm_SimplicialBrouwer_cone_r2_excess_identity
-- name    : SimplicialBrouwer.cone_r2_excess_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:40:38.359707+00:00
-- url     : https://prove2.me/theorems/e58f1e88-3f69-5fc7-a43d-e6c3928a347b
-- title:
--   Cone r2 excess identity: Theorem 8 (Exact `r = 2` Cone Excess Specialization):
-- statement:
--   Theorem 8 (Exact `r = 2` Cone Excess Specialization):
--   At `r = 2`, `4 * (k * (k + 2)) - 3 * (k * (k + 1)) = k * k + 5 * k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.cone_r2_excess_identity` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L203-L210

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.cone_r2_excess_identity (k : Int) :
    4 * (k * (k + 2)) - 3 * (k * (k + 1)) = k * k + 5 * k := by sorry
