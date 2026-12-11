-- Prove2me | Theorems.hex_e4.hex_2e.Thm_Airr_8F3AVS_NonlinearChoiWeyl_a4_character_design_sharp
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.a4_character_design_sharp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:33:10.433614+00:00
-- url     : https://prove2.me/theorems/e42e827a-39c4-59e9-9fef-17621614b8d0
-- title:
--   A4 character design sharp (ARR-2026-5B0SSE6BHG8F3AVS)
-- statement:
--   Formalized theorem `Airr_8F3AVS.NonlinearChoiWeyl.a4_character_design_sharp` from **Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold** (`ARR-2026-5B0SSE6BHG8F3AVS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L466-L467

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.a4_character_design_sharp :
    a4CharSum 0 = 12 ∧ a4CharSum 1 = 0 ∧ a4CharSum 2 = 0 ∧ a4CharSum 3 = 12 := by sorry
