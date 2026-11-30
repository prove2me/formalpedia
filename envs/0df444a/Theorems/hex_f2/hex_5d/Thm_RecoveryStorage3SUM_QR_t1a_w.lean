-- Prove2me | Theorems.hex_f2.hex_5d.Thm_RecoveryStorage3SUM_QR_t1a_w
-- name    : RecoveryStorage3SUM.QR.t1a_w
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:27.025632+00:00
-- url     : https://prove2.me/theorems/f25d7435-a0b1-5dad-8ad9-c44d2add870f
-- title:
--   Word-width facts of a Fiat–Naor guest call
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Width facts of an FN guest call of run `j` (guest width `wg = wgQ S p_j`).
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- Width facts of an FN guest call of run `j` (guest width `wg = wgQ S p_j`). -/
theorem t1a_w (S : QSt) (hS : S.OK) (hQL : S.G.Qfn.length ≤ S.G.bQ) (X : QCtx) (hXS : X.S = S)
    (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    2 ≤ wgQ S (runs j).1 ∧ 2 * wgQ S (runs j).1 + 2 ≤ X.w ∧
    X.gb + X.ub + X.ub * 2 ^ wgQ S (runs j).1 < 2 ^ (X.w - 1) ∧
    2 * (runs j).1 + 2 ≤ 2 ^ (wgQ S (runs j).1 - 1) ∧ 1 ≤ X.TT ∧ X.TT ≤ (runs j).1 ∧
    Win X.w S.G.Qfn.length ∧ wgQ S (runs j).1 ≤ S.G.bQ * (8 * X.lgn) ∧
    ⌈S.G.CQ * Real.log (((2 * (runs j).1 : ℕ) : ℝ) + 2) ^ S.G.eQ * (X.TT : ℝ)⌉₊ ≤ fnSteps X := by sorry

end RecoveryStorage3SUM.QR
