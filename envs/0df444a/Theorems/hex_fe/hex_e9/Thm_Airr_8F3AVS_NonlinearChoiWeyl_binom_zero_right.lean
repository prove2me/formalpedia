-- Prove2me | Theorems.hex_fe.hex_e9.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_zero_right
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.binom_zero_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:30:50.244332+00:00
-- url     : https://prove2.me/theorems/fee9a01f-5ece-586b-8993-c418bc4c8e87
-- title:
--   Binom zero right: Boundary values of `binom`
-- statement:
--   Boundary values of `binom`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.binom_zero_right` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L29-L31

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.binom_zero_right (n : Nat) : binom n 0 = 1 := by sorry
