-- Prove2me | Theorems.hex_e2.hex_c5.Thm_RecoverabilityGeometryV2_mds_centering_exact_gram_1d
-- name    : RecoverabilityGeometryV2.mds_centering_exact_gram_1d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:46:42.999771+00:00
-- url     : https://prove2.me/theorems/e2c5a986-2bbc-5388-93ec-4dfdeb3e2263
-- title:
--   Mds centering exact gram 1d: ! ### Group A4: Universal Classical MDS Gram-Matrix Centering Exactness (1D & 2D)
-- statement:
--   ! ### Group A4: Universal Classical MDS Gram-Matrix Centering Exactness (1D & 2D)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RecoverabilityGeometryV2.mds_centering_exact_gram_1d` from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L138-L194

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.mds_centering_exact_gram_1d (n xi xj S1 S2 : Int) :
    -(n * n * ((xi - xj) * (xi - xj))
      - n * (n * xi * xi - 2 * (xi * S1) + S2)
      - n * (n * xj * xj - 2 * (xj * S1) + S2)
      + (2 * (n * S2) - 2 * (S1 * S1)))
    = 2 * ((n * xi - S1) * (n * xj - S1)) := by sorry
