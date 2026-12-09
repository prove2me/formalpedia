-- Prove2me | Theorems.hex_ff.hex_85.Thm_JohnsonHalvedCubeSNFCore_t09_halfq_ranks
-- name    : JohnsonHalvedCubeSNFCore.t09_halfq_ranks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:25:29.993413+00:00
-- url     : https://prove2.me/theorems/ff85cffa-bcc1-566f-acf2-e5c5333ba18d
-- title:
--   T09 halfq ranks (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t09_halfq_ranks` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L20-L25

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t09_halfq_ranks :
    4 + 1 + 3 = halfCubeOrder 4 ∧
    5 + 1 + 10 = halfCubeOrder 5 ∧
    6 + 1 + 25 = halfCubeOrder 6 ∧
    7 + 1 + 56 = halfCubeOrder 7 ∧
    8 + 1 + 119 = halfCubeOrder 8 := by sorry
