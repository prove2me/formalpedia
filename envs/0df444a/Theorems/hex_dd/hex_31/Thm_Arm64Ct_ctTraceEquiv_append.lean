-- Prove2me | Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
-- name    : Arm64Ct.ctTraceEquiv_append
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.439659+00:00
-- url     : https://prove2.me/theorems/dd319e47-0b93-50e4-861e-5d260f98f5bf
-- title:
--   Constant-time equivalence of traces is preserved by concatenation
-- statement:
--   If `ctTraceEquiv a b` and `ctTraceEquiv c d`, then `ctTraceEquiv (a ++ c) (b ++ d)`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  sorry
