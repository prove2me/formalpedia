-- Prove2me | Theorems.hex_f0.hex_dc.Thm_DegenerateFlexibleColoring_T16_pade_denominator_strictly_tighter
-- name    : DegenerateFlexibleColoring.T16_pade_denominator_strictly_tighter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:45:41.562183+00:00
-- url     : https://prove2.me/theorems/f0dcb52e-c641-534c-9ff3-2ee0f717af7d
-- title:
--   T16 pade denominator strictly tighter: T16: Exact Sharpness of Pade Denominator Shift M - 1/2 - 1/(6M) > M - 1 for ALL M >= 2 (Theorem 1):
-- statement:
--   T16: Exact Sharpness of Pade Denominator Shift M - 1/2 - 1/(6M) > M - 1 for ALL M >= 2 (Theorem 1):
--       In cleared integers (multiplying by 6*M): 6*M^2 - 3*M - 1 > 6*M*(M - 1) for every M >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DegenerateFlexibleColoring.T16_pade_denominator_strictly_tighter` from `src/lean/DegenerateFlexibleColoringCert.lean` (`ARR-2026-2D22NKE9TE90NT7R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadgets for d-Degenerate List Coloring", AIRR.SCIENCE record ARR-2026-2D22NKE9TE90NT7R, https://airr.science/papers/ARR-2026-2D22NKE9TE90NT7R/ (DOI: 10.5281/zenodo.24641984) — src/lean/DegenerateFlexibleColoringCert.lean#L300-L310

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem DegenerateFlexibleColoring.T16_pade_denominator_strictly_tighter (M : Nat) (hM : 2 ≤ M) :
    6 * M * (M - 1) < 6 * M * M - 3 * M - 1 := by sorry
