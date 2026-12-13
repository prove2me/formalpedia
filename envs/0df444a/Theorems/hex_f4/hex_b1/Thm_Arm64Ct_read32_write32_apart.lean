-- Prove2me | Theorems.hex_f4.hex_b1.Thm_Arm64Ct_read32_write32_apart
-- name    : Arm64Ct.read32_write32_apart
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.098143+00:00
-- url     : https://prove2.me/theorems/f4b13f71-7c2b-552e-ba3e-3f6cc923905e
-- title:
--   A 32-bit read apart from a 32-bit write is unchanged
-- statement:
--   If `Apart x 4 a 4`, then `(m.write32 a v).read32 x = m.read32 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read32_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x := by
  sorry
