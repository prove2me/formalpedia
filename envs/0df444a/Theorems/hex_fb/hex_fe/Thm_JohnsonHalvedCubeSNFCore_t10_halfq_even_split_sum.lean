-- Prove2me | Theorems.hex_fb.hex_fe.Thm_JohnsonHalvedCubeSNFCore_t10_halfq_even_split_sum
-- name    : JohnsonHalvedCubeSNFCore.t10_halfq_even_split_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:25:38.420222+00:00
-- url     : https://prove2.me/theorems/fbfec324-45a1-543f-b2f0-146143c12a5b
-- title:
--   T10 halfq even split sum (ARR-2026-6EMVT3CFN388FBDX)
-- statement:
--   Formalized theorem `JohnsonHalvedCubeSNFCore.t10_halfq_even_split_sum` from **Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d** (`ARR-2026-6EMVT3CFN388FBDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/JohnsonHalvedCubeSNFCore.lean` (`ARR-2026-6EMVT3CFN388FBDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Distance Rank Collapse and Exact All-n Integral Smith Normal Forms of Johnson Graphs J(n,k) and Halved Hypercubes 1/2 Q_d", AIRR.SCIENCE record ARR-2026-6EMVT3CFN388FBDX, https://airr.science/papers/ARR-2026-6EMVT3CFN388FBDX/ â€” src/lean/JohnsonHalvedCubeSNFCore.lean#L27-L28

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem JohnsonHalvedCubeSNFCore.t10_halfq_even_split_sum (a b x : Nat) :
    (a + b) - a - b + x = x := by sorry
