-- Prove2me | Theorems.hex_fc.hex_52.Thm_Arm64Ct_clean_append
-- name    : Arm64Ct.clean_append
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.424732+00:00
-- url     : https://prove2.me/theorems/fc52ad56-a88b-52e7-87e3-8848bc582803
-- title:
--   Clean traces are closed under concatenation
-- statement:
--   If `Clean a` and `Clean b`, then `Clean (a ++ b)`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.clean_append {a b : List Effect} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by sorry
