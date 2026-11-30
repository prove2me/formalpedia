-- Prove2me | Theorems.hex_fe.hex_f5.Thm_RecoveryStorage3SUM_PR_ph_att
-- name    : RecoveryStorage3SUM.PR.ph_att
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:01.084045+00:00
-- url     : https://prove2.me/theorems/fef5f4af-06d8-4120-bd1b-88ee9e988ff9
-- title:
--   Preprocessing phase: accepted attempts
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For each of the $J$ runs, repeat at most $c_A\lg n$ attempts: draw a uniform prime of $[R_p,2R_p)$ and $K$ balanced partitions (Fisher–Yates shuffle and label shuffle), compute the loads $d^{(k)}_{i,r}$ of unmarked pairs and accept when the load check passes (lines 3–7 of Algorithm 1).
--
--   **Form.** For the static data of the construction there is host code in the verified structured language, depending only on that static data, such that from every memory state satisfying the invariant of the preceding phases it runs to a state satisfying the invariant of this phase, within a constant times the phase's cost shape. The code is coin-free unless the phase draws the coins of the sampler, in which case its coin draws are exactly the sampler's.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-- P6: `J` runs of capped attempts (prime, `K` partitions, load check); coins `c1 .. c2`. -/
theorem ph_att (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w), X.S_pr A → X.ExtInit A →
    Runs X.E ph A X.c1 (κ * X.shAtt) (fun A' c' => X.S_att A' ∧ X.ExtInit A' ∧ c' = X.c2) := by sorry

end RecoveryStorage3SUM.PR
