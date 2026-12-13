-- Prove2me | Theorems.hex_f5.hex_4d.Thm_Arm64Ct_rwN_wrote
-- name    : Arm64Ct.rwN_wrote
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.340438+00:00
-- url     : https://prove2.me/theorems/f54dffc1-56d1-5345-b98a-cfe3ab4e60c1
-- title:
--   Readable-writable ranges survive writes
-- statement:
--   If `Wrote A m m'` and `RwN m x n`, then `RwN m' x n`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.rwN_wrote {A : BitVec 64 → Prop} {m m' : Memory} {x : BitVec 64} {n : Nat}
    (hw : Wrote A m m') (h : RwN m x n) : RwN m' x n := by
  sorry
