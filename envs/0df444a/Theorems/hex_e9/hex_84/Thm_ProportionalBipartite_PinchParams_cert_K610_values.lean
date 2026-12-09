-- Prove2me | Theorems.hex_e9.hex_84.Thm_ProportionalBipartite_PinchParams_cert_K610_values
-- name    : ProportionalBipartite.PinchParams.cert_K610_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:38:33.106828+00:00
-- url     : https://prove2.me/theorems/e984656d-bf01-5c57-9ca0-89db2d93707c
-- title:
--   Cert K610 values (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.cert_K610_values` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L261-L264

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.cert_K610_values :
    K610Params.a = 6 ∧ K610Params.b = 10 ∧ K610Params.k = 8 ∧
    K610Params.q = 4 ∧ K610Params.j0 = 2 ∧ K610Params.p = 5 := by sorry
