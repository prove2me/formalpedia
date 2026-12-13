-- Prove2me | Theorems.hex_dd.hex_cc.Thm_Arm64Ct_wrote_write32
-- name    : Arm64Ct.wrote_write32
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.403115+00:00
-- url     : https://prove2.me/theorems/ddccb532-552d-5bee-bfe6-660b92b53d05
-- title:
--   A 32-bit write inside the footprint
-- statement:
--   If `Wrote A m m'`, the 4 bytes from `a` are readable-writable in `m'` and all lie in `A`, then `Wrote A m (m'.write32 a v)`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_write32 {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') (a : BitVec 64)
    (v : BitVec 32) (hrw : RwN m' a 4) (hA : ∀ i, i < 4 → A (a + BitVec.ofNat 64 i)) :
    Wrote A m (m'.write32 a v) := by
  sorry
