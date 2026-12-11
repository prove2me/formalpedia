-- Prove2me | Theorems.hex_fc.hex_bf.Thm_SU2Migdal_sl2_trace_inv_sum
-- name    : SU2Migdal.sl2_trace_inv_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:25.716421+00:00
-- url     : https://prove2.me/theorems/fcbf5792-59e5-53c1-a958-5e58b0339424
-- title:
--   Sl2 trace inv sum (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.sl2_trace_inv_sum` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L476-L480

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.sl2_trace_inv_sum (A B : IntMat2) :
    IntMat2.tr (IntMat2.mul A B) + IntMat2.tr (IntMat2.mul A (IntMat2.adj B)) =
      IntMat2.tr A * IntMat2.tr B := by sorry
