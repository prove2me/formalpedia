-- Prove2me | Theorems.hex_dc.hex_db.Thm_CliffordSchurWeyl_thm36_clifford_haar_ratio_peak_d8
-- name    : CliffordSchurWeyl.thm36_clifford_haar_ratio_peak_d8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:29:01.522284+00:00
-- url     : https://prove2.me/theorems/dcdb557f-881d-53db-83dd-3e7be4d5e3cb
-- title:
--   Thm36 clifford haar ratio peak d8: Theorem 36: Peak of Clifford-to-Haar quartic commutator ratio 2d(d-3)/(d-2)^2 at d = 8 (20/9):
-- statement:
--   Theorem 36: Peak of Clifford-to-Haar quartic commutator ratio 2d(d-3)/(d-2)^2 at d = 8 (20/9):
--       for every d >= 8, 2 < 2d(d-3)/(d-2)^2 <= 20/9.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm36_clifford_haar_ratio_peak_d8` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L789-L810

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm36_clifford_haar_ratio_peak_d8 (d : Int) (hd : 8 ≤ d) :
    2 * ((d - 2) * (d - 2)) < 2 * d * (d - 3) ∧
    9 * (2 * d * (d - 3)) ≤ 20 * ((d - 2) * (d - 2)) := by sorry
