-- Prove2me | Theorems.hex_ed.hex_a0.Thm_SU2Migdal_chebU_ode_eval
-- name    : SU2Migdal.chebU_ode_eval
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:10:16.676706+00:00
-- url     : https://prove2.me/theorems/eda0f51f-6381-5274-83dc-3a18db4363ad
-- title:
--   Cheb U ode eval: Theorem 1 (Chebyshev Differential Equation for ALL n and ALL w):
-- statement:
--   Theorem 1 (Chebyshev Differential Equation for ALL n and ALL w):
--       (1 - w^2) U_n''(w) - 3 w U_n'(w) + n(n+2) U_n(w) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.chebU_ode_eval` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L293-L329

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.chebU_ode_eval (n : Nat) (w : Int) :
    (1 - w * w) * pEval (pDeriv (pDeriv (chebU n))) w
      - 3 * w * pEval (pDeriv (chebU n)) w
      + casimir4 n * pEval (chebU n) w = 0 := by sorry
