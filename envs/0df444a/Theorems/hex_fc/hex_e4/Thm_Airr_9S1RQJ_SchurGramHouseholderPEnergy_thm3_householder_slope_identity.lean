-- Prove2me | Theorems.hex_fc.hex_e4.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm3_householder_slope_identity
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_slope_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:05.21193+00:00
-- url     : https://prove2.me/theorems/fce46515-3ee8-530e-b77b-e61b6472bd88
-- title:
--   Thm3 householder slope identity: **Theorem 3(g) (Exact Linear Slope Identity for `p_c^O(k+1) ≥ 2 - 2/k`):**
-- statement:
--   **Theorem 3(g) (Exact Linear Slope Identity for `p_c^O(k+1) ≥ 2 - 2/k`):**
--   The linear violation coefficient `p (k - 2) - 2 (k - 1)(p - 1)` equals `(2k - 2) - k p` identically,
--   strictly positive iff `p < 2 - 2/k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_slope_identity` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L661-L669

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_slope_identity (k p : Int) :
    p * (k - 2) - 2 * (k - 1) * (p - 1) = (2 * k - 2) - k * p := by sorry
