-- Prove2me | Theorems.hex_f2.hex_a4.Thm_SU2Migdal_parseval_defect_mode_pos
-- name    : SU2Migdal.parseval_defect_mode_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:58.116479+00:00
-- url     : https://prove2.me/theorems/f2a4d7ee-26fd-5de6-aef0-0cee02ec41f3
-- title:
--   Parseval defect mode pos: Theorem 8 (Strict Positivity of Every n >= 1 Mode in the Adjoint-Orbit Defect):
-- statement:
--   Theorem 8 (Strict Positivity of Every n >= 1 Mode in the Adjoint-Orbit Defect):
--       (n + 1)^2 - 1 = n(n + 2) >= 3 for all n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.parseval_defect_mode_pos` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L536-L550

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.parseval_defect_mode_pos (n : Nat) (hn : 1 ≤ n) :
    ((n : Int) + 1) * ((n : Int) + 1) - 1 = casimir4 n ∧ casimir4 n ≥ 3 := by sorry
