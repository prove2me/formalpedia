-- Prove2me | Theorems.hex_e9.hex_d7.Thm_Arm64Ct_memFrame_of_wrote
-- name    : Arm64Ct.memFrame_of_wrote
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.378703+00:00
-- url     : https://prove2.me/theorems/e9d7082a-3ca3-50d2-8bbb-e087984a460e
-- title:
--   A memory written only on a footprint is a memory frame of it
-- statement:
--   If `Wrote A s₀.mem s.mem`, then `MemFrame A s₀ s` (memory outside `A` has the same permission, VM metadata and byte).
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.memFrame_of_wrote {A : BitVec 64 → Prop} {s₀ s : State} (h : Wrote A s₀.mem s.mem) :
    MemFrame A s₀ s := by
  sorry
