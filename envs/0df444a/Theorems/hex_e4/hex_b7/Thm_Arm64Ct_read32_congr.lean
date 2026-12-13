-- Prove2me | Theorems.hex_e4.hex_b7.Thm_Arm64Ct_read32_congr
-- name    : Arm64Ct.read32_congr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.08927+00:00
-- url     : https://prove2.me/theorems/e4b7f654-80cf-5140-b893-4dc59b38c970
-- title:
--   A 32-bit read depends only on its 4 bytes
-- statement:
--   If `m'` and `m` have the same byte at every address satisfying `P`, and the 4 bytes from `x` all satisfy `P`, then `m'.read32 x = m.read32 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read32_congr {m m' : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64)
    (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  sorry
