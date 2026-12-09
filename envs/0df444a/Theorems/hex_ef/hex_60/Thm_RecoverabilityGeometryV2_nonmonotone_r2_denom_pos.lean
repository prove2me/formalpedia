-- Prove2me | Theorems.hex_ef.hex_60.Thm_RecoverabilityGeometryV2_nonmonotone_r2_denom_pos
-- name    : RecoverabilityGeometryV2.nonmonotone_r2_denom_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:46:36.722496+00:00
-- url     : https://prove2.me/theorems/ef600b75-ec2f-57f7-b35c-8f6c9faecca8
-- title:
--   Nonmonotone r2 denom pos (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.nonmonotone_r2_denom_pos` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L60-L67

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.nonmonotone_r2_denom_pos (a b : Int) (ha : a > b) (hb : b > 0) :
    4 * (a * a - a * b + b * b) > 0 := by sorry
