-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Arm64Ct_read64_congr
-- name    : Arm64Ct.read64_congr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.642579+00:00
-- url     : https://prove2.me/theorems/e75c0c7b-ac60-5575-994d-4c4f61e2e889
-- title:
--   A 64-bit read depends only on its 8 bytes
-- statement:
--   If `m'` and `m` have the same byte at every address satisfying `P`, and the 8 bytes from `x` all satisfy `P`, then `m'.read64 x = m.read64 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read64_congr {m m' : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64)
    (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  sorry
