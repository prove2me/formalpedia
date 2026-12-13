-- Prove2me | Theorems.hex_e6.hex_72.Thm_Arm64Ct_rwN_sub
-- name    : Arm64Ct.rwN_sub
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.926569+00:00
-- url     : https://prove2.me/theorems/e672f65a-f450-554a-bbe7-62db66501f23
-- title:
--   A sub-range of a readable-writable range is readable-writable
-- statement:
--   If `RwN m x n` and `o + k ≤ n`, then `RwN m (x + o) k`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := by
  sorry
