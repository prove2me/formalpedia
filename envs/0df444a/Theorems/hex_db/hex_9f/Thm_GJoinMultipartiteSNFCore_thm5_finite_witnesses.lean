-- Prove2me | Theorems.hex_db.hex_9f.Thm_GJoinMultipartiteSNFCore_thm5_finite_witnesses
-- name    : GJoinMultipartiteSNFCore.thm5_finite_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:57.927705+00:00
-- url     : https://prove2.me/theorems/db9fbf09-0513-5367-97de-a80aa0a067ed
-- title:
--   Thm5 finite witnesses: Theorem 5: Axiom-Free Concrete Exact Arithmetic Witnesses (0 axioms via decide)
-- statement:
--   Theorem 5: Axiom-Free Concrete Exact Arithmetic Witnesses (0 axioms via decide).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GJoinMultipartiteSNFCore.thm5_finite_witnesses` from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L112-L122

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm5_finite_witnesses :
    (2 ^ 4 * 7 = 2 ^ 3 * 14) ∧
    (4 * 2 ^ (8 - 4 + 1) = 32 * 4) ∧
    (1 * 2 ^ (20 - 4 + 1) * (2 * 4 * 6) = 2 ^ 12 * 4 ^ 3 * 24) ∧
    (16 * (5 * (4 * 8 * 12 * 16) + 2 * (1536 + 768 + 512 + 384)) = 4 * 8 * 8 * 2320) ∧
    (1 + 3 = 4 ∧ 4 * 1 + 3 * 1 = 7) ∧
    (1 + 3 + 2 = 6) ∧
    (1 * 40 = 40) ∧
    (5 * 100 = 500) := by sorry
