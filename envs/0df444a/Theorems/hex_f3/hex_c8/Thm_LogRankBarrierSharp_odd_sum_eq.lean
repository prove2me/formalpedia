-- Prove2me | Theorems.hex_f3.hex_c8.Thm_LogRankBarrierSharp_odd_sum_eq
-- name    : LogRankBarrierSharp.odd_sum_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:53:08.60916+00:00
-- url     : https://prove2.me/theorems/f3c8f794-c698-51f0-a2f5-f73e873a9565
-- title:
--   Odd sum eq (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.odd_sum_eq` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1430-L1458

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.odd_sum_eq (k : Nat) (hk : 1 ≤ k) (c : Int) (a : Nat → Int) :
    ∀ t : Nat, t ≤ k - 1 →
      a (2 * (k - 1 - t) + 1) + c * quadQuot k c a (2 * (k - 1 - t) + 1) =
      sumInt (t + 1) (fun j => a (2 * (k - 1 - t + j) + 1) * c ^ j) := by sorry
