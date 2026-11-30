-- Prove2me | Theorems.hex_ea.hex_15.Thm_RecoveryStorage3SUM_QR_ph_tgt
-- name    : RecoveryStorage3SUM.QR.ph_tgt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:00:32.332131+00:00
-- url     : https://prove2.me/theorems/ea15cc33-8d85-49e2-bb11-32ffe3ef5138
-- title:
--   Query phase: targets
-- statement:
--   This phase is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For every target $c$ and run $j$: query the $KL$ Fiat–Naor structures at $r=c\bmod p_j$ through the interpreter, verify the answers, expand the discovered first coordinates over the buckets with reading cap $L$, compute $z_j(c)$ and update the answer (Algorithms 2–3).
--
--   **Form.** For the static data of the construction there is host code in the verified structured language, depending only on that static data, such that from every memory state satisfying the invariant of the preceding phases it runs to a state satisfying the invariant of this phase, within a constant times the phase's cost shape. The code is coin-free unless the phase draws the coins of the sampler, in which case its coin draws are exactly the sampler's.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Run `j`, target `i`: `KL` FN guest calls, verification, dedup, capped expansion, `z_j > 0`. -/
theorem ph_tgt (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ i < X.cs.length, ∀ Z : ZS, TInv X Rl runs dr j i Z → Z.v vI = i →
        Z.v vONE2 = 1 → Z.v vNC = X.cs.length →
        ZRuns E X.w ph Z (k₀ * shTgt X) (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧
          Z'.v vI = Z.v vI ∧ Z'.v vNC = Z.v vNC ∧ Z'.v vONE2 = Z.v vONE2) := by sorry

end RecoveryStorage3SUM.QR
