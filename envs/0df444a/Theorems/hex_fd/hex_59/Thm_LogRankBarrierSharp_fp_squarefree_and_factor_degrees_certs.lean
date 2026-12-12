-- Prove2me | Theorems.hex_fd.hex_59.Thm_LogRankBarrierSharp_fp_squarefree_and_factor_degrees_certs
-- name    : LogRankBarrierSharp.fp_squarefree_and_factor_degrees_certs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:51:54.169341+00:00
-- url     : https://prove2.me/theorems/fd59f807-da38-5f82-8662-9a4b00296cb4
-- title:
--   Fp squarefree and factor degrees certs: **Theorem 4B (Zero-Axiom `F_p[x]` Squarefreeness & Frobenius Factor-Degree Certificates):**
-- statement:
--   **Theorem 4B (Zero-Axiom `F_p[x]` Squarefreeness & Frobenius Factor-Degree Certificates):**
--       Machine-checks `gcd(P, P') = 1` (squarefreeness) AND exact Frobenius GCD degrees
--       `deg gcd(x^(p^k) - x, P)` in `F_p[x]` for:
--       (1) Lehmer `L_10` mod 2 (squarefree, 5+5) and mod 3 (squarefree, 2+8), sealing `Q`-irreducibility;
--       (2) Salem `S_6` mod 2 (squarefree, 2+4) and mod 3 (squarefree, 3+3), sealing `Q`-irreducibility;
--       (3) Salem `S_4` mod 2 (squarefree, irreducible);
--       (4) Non-unit `c = 2` quartic `P_2` mod 3 and mod 7 (squarefree, irreducible);
--       (5) Base `D_4` quartic `x^4 - 13x^2 + 11` mod 3 (squarefree, irreducible);
--       (6) Base `S_3` cubics `t^3 - 6t^2 + 7t - 1` mod 2 and `t^3 - 4t + 1` mod 3 (squarefree, irreducible).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.fp_squarefree_and_factor_degrees_certs` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1698-L1742

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.fp_squarefree_and_factor_degrees_certs :
    -- 1. Lehmer L_10 mod 2: squarefree + 5+5
    fpSquarefree 2 (polyOfInt 2 polyL10) = true ∧
    ([1, 2, 3, 4, 5].map (fun k => fpFrobGcdDeg 2 k (polyOfInt 2 polyL10)) = [0, 0, 0, 0, 10]) ∧
    -- 2. Lehmer L_10 mod 3: squarefree + 2+8
    fpSquarefree 3 (polyOfInt 3 polyL10) = true ∧
    ([1, 2, 3, 4, 5].map (fun k => fpFrobGcdDeg 3 k (polyOfInt 3 polyL10)) = [0, 2, 0, 2, 0]) ∧
    -- 3. Salem S_6 mod 2: squarefree + 2+4
    fpSquarefree 2 (polyOfInt 2 polyS6) = true ∧
    ([1, 2, 3].map (fun k => fpFrobGcdDeg 2 k (polyOfInt 2 polyS6)) = [0, 2, 0]) ∧
    -- 4. Salem S_6 mod 3: squarefree + 3+3
    fpSquarefree 3 (polyOfInt 3 polyS6) = true ∧
    ([1, 2, 3].map (fun k => fpFrobGcdDeg 3 k (polyOfInt 3 polyS6)) = [0, 0, 6]) ∧
    -- 5. Salem S_4 mod 2: squarefree + irreducible (Rabin)
    fpSquarefree 2 (polyOfInt 2 polyS4) = true ∧
    fpFrobGcdDeg 2 2 (polyOfInt 2 polyS4) = 0 ∧
    fpPowXMod 2 16 (polyOfInt 2 polyS4) = [0, 1] ∧
    -- 6. Non-unit P_2 mod 3 and mod 7: squarefree + irreducible (Rabin)
    fpSquarefree 3 (polyOfInt 3 polyP2) = true ∧
    fpFrobGcdDeg 3 2 (polyOfInt 3 polyP2) = 0 ∧
    fpPowXMod 3 81 (polyOfInt 3 polyP2) = [0, 1] ∧
    fpSquarefree 7 (polyOfInt 7 polyP2) = true ∧
    fpFrobGcdDeg 7 2 (polyOfInt 7 polyP2) = 0 ∧
    fpPowXMod 7 2401 (polyOfInt 7 polyP2) = [0, 1] ∧
    -- 7. Base D_4 quartic x^4 - 13x^2 + 11 mod 3: squarefree + irreducible
    fpSquarefree 3 (polyOfInt 3 polyF4) = true ∧
    fpFrobGcdDeg 3 2 (polyOfInt 3 polyF4) = 0 ∧
    fpPowXMod 3 81 (polyOfInt 3 polyF4) = [0, 1] ∧
    -- 8. Base S_3 cubics g_3 mod 2 and f_3 mod 3: squarefree + irreducible
    fpSquarefree 2 (polyOfInt 2 polyG3) = true ∧
    fpFrobGcdDeg 2 1 (polyOfInt 2 polyG3) = 0 ∧
    fpPowXMod 2 8 (polyOfInt 2 polyG3) = [0, 1] ∧
    fpSquarefree 3 (polyOfInt 3 polyF3) = true ∧
    fpFrobGcdDeg 3 1 (polyOfInt 3 polyF3) = 0 ∧
    fpPowXMod 3 27 (polyOfInt 3 polyF3) = [0, 1] := by sorry
