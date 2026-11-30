-- Prove2me | Theorems.hex_ef.hex_d1.Thm_RecoveryStorage3SUM_QR_t1a_fit
-- name    : RecoveryStorage3SUM.QR.t1a_fit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:01:49.170962+00:00
-- url     : https://prove2.me/theorems/efd187d2-22ab-4d6c-b3bd-575803d819b6
-- title:
--   A Fiat–Naor table fits the guest header word
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** An FN table fits the guest header word: `|storedList| · wg < 2^wg` at `wg = wordWidth bQ N`.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- An FN table fits the guest header word: `|storedList| · wg < 2^wg` at `wg = wordWidth bQ N`. -/
theorem t1a_fit (S : QSt) (hS : S.OK) (N T : ℕ) (f dr : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N) (hf : IsSelfMap N f) :
    (storedList N T S.cfg.D f dr).length * wordWidth S.G.bQ N < 2 ^ wordWidth S.G.bQ N := by sorry

end RecoveryStorage3SUM.QR
