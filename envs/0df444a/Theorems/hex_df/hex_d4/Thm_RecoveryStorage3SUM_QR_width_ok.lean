-- Prove2me | Theorems.hex_df.hex_d4.Thm_RecoveryStorage3SUM_QR_width_ok
-- name    : RecoveryStorage3SUM.QR.width_ok
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:57.643061+00:00
-- url     : https://prove2.me/theorems/dfd49a5e-fcaf-4522-9d1c-1d148d90dc47
-- title:
--   Word-width facts for the query program
-- statement:
--   This lemma is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For all sufficiently large word-width multipliers, every numeric bound used by the query program fits in a word.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Basic host width facts. -/
theorem width_ok (S : QSt) (hS : S.OK) : ∀ X : QCtx, X.S = S →
    2 ≤ X.w ∧ (X.JJ : ℤ) < 2 ^ (X.w - 1) ∧ (X.cs.length : ℤ) < 2 ^ (X.w - 1) := by sorry

end RecoveryStorage3SUM.QR
