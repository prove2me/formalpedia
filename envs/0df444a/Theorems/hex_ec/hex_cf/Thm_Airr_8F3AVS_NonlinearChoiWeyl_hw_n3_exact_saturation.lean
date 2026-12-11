-- Prove2me | Theorems.hex_ec.hex_cf.Thm_Airr_8F3AVS_NonlinearChoiWeyl_hw_n3_exact_saturation
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.hw_n3_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:33:44.031337+00:00
-- url     : https://prove2.me/theorems/eccfca3a-4d05-51c9-9ea6-2a0786648935
-- title:
--   Hw n3 exact saturation: Exact Heisenberg-Weyl `SU(3)` saturation (Theorem 3.2): all 9 matrices `X^a Z^b`
-- statement:
--   Exact Heisenberg-Weyl `SU(3)` saturation (Theorem 3.2): all 9 matrices `X^a Z^b`
--       have `det = 1` and `|Tr(U_i^* U_j)|^2 = 9 * delta_{ij}`, yielding Gram matrix
--       `9 I_9 - (c + 1) J_9` and exact threshold `c_*(3, k) = (9 - k) / k` for `1 <= k <= 9`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.hw_n3_exact_saturation` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L598-L609

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.hw_n3_exact_saturation :
    (List.finRange 3).all (fun a =>
      (List.finRange 3).all (fun b => decide (det3E (hw3 a b) = EInt.one))) = true ∧
    (List.finRange 3).all (fun a1 =>
      (List.finRange 3).all (fun b1 =>
        (List.finRange 3).all (fun a2 =>
          (List.finRange 3).all (fun b2 =>
            let tr := hsInner3E (hw3 a1 b1) (hw3 a2 b2)
            decide (tr.normSq = if a1 = a2 && b1 = b2 then 9 else 0))))) = true := by sorry
