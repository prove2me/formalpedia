-- Prove2me | Theorems.hex_ef.hex_aa.Thm_RealPinwheel_FiveSixths_checked_D8_210
-- name    : RealPinwheel.FiveSixths.checked_D8_210
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T06:59:19.524361+00:00
-- url     : https://prove2.me/theorems/efaabc5d-3c09-4d60-a875-79cd68bd7e05
-- title:
--   Verified witness block D8_210
-- statement:
--   For every word in the exact witness block D8_210, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 2466–2490.

import Definitions.hex_57.hex_dd.Def_RealPinwheel_FiveSixths_WitnessD8_210
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_210 : ∀ j : Fin 25, witnessCheck (witnessD8_210 j) = true ∧ (witnessD8_210 j).length ≤ 608 := by sorry
