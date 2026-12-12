-- Prove2me | Theorems.hex_e4.hex_ab.Thm_LogRankBarrierSharp_b3_permComp_mem
-- name    : LogRankBarrierSharp.b3_permComp_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:50:41.618923+00:00
-- url     : https://prove2.me/theorems/e4abe22c-0e78-5796-a434-995e9fe1966b
-- title:
--   B3 perm Comp mem (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.b3_permComp_mem` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1215-L1220

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.b3_permComp_mem {p q : Nat × Nat × Nat}
    (hp : p ∈ b3Perms) (hq : q ∈ b3Perms) : permComp p q ∈ b3Perms := by sorry
