-- Prove2me | Theorems.hex_ee.hex_2a.Thm_RecoverabilityGeometryV2_mds_centering_exact_gram_2d
-- name    : RecoverabilityGeometryV2.mds_centering_exact_gram_2d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:46:55.584209+00:00
-- url     : https://prove2.me/theorems/ee2a754c-522f-585a-8a50-677a8f775263
-- title:
--   Mds centering exact gram 2d (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.mds_centering_exact_gram_2d` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L196-L211

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.mds_centering_exact_gram_2d (n xi xj yi yj Sx1 Sx2 Sy1 Sy2 : Int) :
    -(n * n * ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj))
      - n * ((n * xi * xi - 2 * (xi * Sx1) + Sx2) + (n * yi * yi - 2 * (yi * Sy1) + Sy2))
      - n * ((n * xj * xj - 2 * (xj * Sx1) + Sx2) + (n * yj * yj - 2 * (yj * Sy1) + Sy2))
      + ((2 * (n * Sx2) - 2 * (Sx1 * Sx1)) + (2 * (n * Sy2) - 2 * (Sy1 * Sy1))))
    = 2 * ((n * xi - Sx1) * (n * xj - Sx1)) + 2 * ((n * yi - Sy1) * (n * yj - Sy1)) := by sorry
