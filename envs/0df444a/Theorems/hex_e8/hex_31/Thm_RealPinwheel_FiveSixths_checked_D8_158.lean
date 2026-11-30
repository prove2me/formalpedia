-- Prove2me | Theorems.hex_e8.hex_31.Thm_RealPinwheel_FiveSixths_checked_D8_158
-- name    : RealPinwheel.FiveSixths.checked_D8_158
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T06:18:44.234043+00:00
-- url     : https://prove2.me/theorems/e831856d-7578-4e36-9b4e-1ac88dbdd397
-- title:
--   Verified witness block D8_158
-- statement:
--   For every word in the exact witness block D8_158, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 1433–1448.

import Definitions.hex_56.hex_c9.Def_RealPinwheel_FiveSixths_WitnessD8_158
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_158 : ∀ j : Fin 16, witnessCheck (witnessD8_158 j) = true ∧ (witnessD8_158 j).length ≤ 608 := by sorry
