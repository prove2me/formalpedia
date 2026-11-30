-- Prove2me | Theorems.hex_e4.hex_ec.Thm_RecoveryStorage3SUM_QR_t1b
-- name    : RecoveryStorage3SUM.QR.t1b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:49.081773+00:00
-- url     : https://prove2.me/theorems/e4ecdfe0-1197-52dc-8df2-6ccd5c563812
-- title:
--   Target phase: verification and deduplication of an inverted value
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Verification of FN answer `u` and deduplication of the discovered value (marks in region `tg0 + KL`, list in array `DISC`).
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Verification of FN answer `u` and deduplication of the discovered value (marks in region
`tg0 + KL`, list in array `DISC`). -/
theorem t1b (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ u < X.KK * X.LL, ∀ Z : ZS,
      CInv X Rl runs dr j i u Z →
      ZRuns E X.w ph Z k₀ (fun Z' => DInv X Rl runs dr j i (u + 1) Z' ∧ Z'.v vU = u ∧
        Z'.v vONE3 = 1) := by sorry

end RecoveryStorage3SUM.QR
