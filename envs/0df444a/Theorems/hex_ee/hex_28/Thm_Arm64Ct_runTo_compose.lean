-- Prove2me | Theorems.hex_ee.hex_28.Thm_Arm64Ct_runTo_compose
-- name    : Arm64Ct.runTo_compose
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.371758+00:00
-- url     : https://prove2.me/theorems/ee284f6e-6d1e-5847-8f7a-267ab312a770
-- title:
--   Composing a run to an inner stop with a run to an outer stop
-- statement:
--   If `RunTo prog stopIn t u a`, `RunTo prog stopOut u v b`, and no running state that does not satisfy `stopIn` satisfies `stopOut`, then `RunTo prog stopOut t v (a ++ b)`. The hypothesis on the stops says the first run passes no state where the outer stop holds.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect} (h1 : RunTo prog stopIn t u a)
    (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  sorry
