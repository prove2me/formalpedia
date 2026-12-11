-- Prove2me | Theorems.hex_ea.hex_ed.Thm_SU2Migdal_su2_fierz_single_loop
-- name    : SU2Migdal.su2_fierz_single_loop
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:07.645701+00:00
-- url     : https://prove2.me/theorems/eaed7d2f-96cb-5375-b482-6ce9f6f21b4f
-- title:
--   Su2 fierz single loop: Theorem 3 (Exact Fundamental SU(2) Fierz Identities over Z[i]):
-- statement:
--   Theorem 3 (Exact Fundamental SU(2) Fierz Identities over Z[i]):
--       (a) sum_a Tr((2 T_a) A (2 T_a) B) = -2 Tr(A) Tr(B) + Tr(A B),
--       (b) sum_a Tr((2 T_a) A) Tr((2 T_a) B) = -2 Tr(A B) + Tr(A) Tr(B).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.su2_fierz_single_loop` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L431-L444

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.su2_fierz_single_loop (A B : Mat2) :
    let lhs := GInt.add (GInt.add (Mat2.tr (Mat2.mul (Mat2.mul S1 A) (Mat2.mul S1 B)))
                                  (Mat2.tr (Mat2.mul (Mat2.mul S2 A) (Mat2.mul S2 B))))
                        (Mat2.tr (Mat2.mul (Mat2.mul S3 A) (Mat2.mul S3 B)))
    let rhs := GInt.add (GInt.mul (GInt.ofInt (-2)) (GInt.mul (Mat2.tr A) (Mat2.tr B)))
                        (Mat2.tr (Mat2.mul A B))
    lhs = rhs := by sorry
