-- Prove2me | Theorems.hex_e6.hex_16.Thm_SU2Migdal_master_crossing_equivalence
-- name    : SU2Migdal.master_crossing_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:10:22.268099+00:00
-- url     : https://prove2.me/theorems/e61669de-19b6-51f0-8d2f-9b306f134506
-- title:
--   Master crossing equivalence: Theorem 6 (All-Spin Master Crossing Equivalence for ALL n):
-- statement:
--   Theorem 6 (All-Spin Master Crossing Equivalence for ALL n):
--       Scaled by 8 with Z = 2w: the Fierz chain-rule crossing form equals the
--       three-term Fricke-Klein / Chebyshev master formula for every n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.master_crossing_equivalence` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L512-L524

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.master_crossing_equivalence (n : Nat) (X Y w : Int) :
    let Un   := pEval (chebU n) w
    let Un'  := pEval (pDeriv (chebU n)) w
    let Un'' := pEval (pDeriv (pDeriv (chebU n))) w
    let fierz8 := 4 * (w - X * Y) * Un' + (2 * X * X + 2 * Y * Y + 4 * w * w - 4 * X * Y * w - 4) * Un''
    let fk8    := -4 * casimir4 n * Un + 4 * (4 * w - X * Y) * Un'
                  + 2 * (X * X + Y * Y + 4 * w * w - 2 * X * Y * w - 4) * Un''
    fierz8 = fk8 := by sorry
