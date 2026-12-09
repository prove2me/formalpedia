-- Prove2me | Theorems.hex_df.hex_0f.Thm_ProportionalBipartite_eta_le_k_mul_propUpper
-- name    : ProportionalBipartite.eta_le_k_mul_propUpper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:37:43.542135+00:00
-- url     : https://prove2.me/theorems/df0fa0b2-9801-5cb0-9360-e231da47db13
-- title:
--   Eta le k mul prop Upper: Exact supply inequality `eta <= k * propUpper eta k` (core of Condition U slack)
-- statement:
--   Exact supply inequality `eta <= k * propUpper eta k` (core of Condition U slack).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.eta_le_k_mul_propUpper` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L104-L110

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.eta_le_k_mul_propUpper {eta k : Nat} (hk : 1 ≤ k) :
    eta ≤ k * propUpper eta k := by sorry
