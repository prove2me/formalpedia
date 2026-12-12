-- Prove2me | Theorems.hex_ef.hex_ee.Thm_SandpileSharpHessianExt_cylindrical_W1_sharpness_all_d
-- name    : SandpileSharpHessianExt.cylindrical_W1_sharpness_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:15:34.325491+00:00
-- url     : https://prove2.me/theorems/efee7937-6649-59c7-b13d-9787b3427560
-- title:
--   Cylindrical W1 sharpness all d: Universal `d`-dimensional cylindrical sharpness at `c = 1/4, eps = 1/8` (Theorem 5.1(ii)):
-- statement:
--   Universal `d`-dimensional cylindrical sharpness at `c = 1/4, eps = 1/8` (Theorem 5.1(ii)):
--   for EVERY dimension `d >= 2` and distinct `i != j : Fin d`, the cylindrical lift
--   `g_d(x) := gW1(x i, x j)` satisfies `g_d(0) = 0`, `discLapD g_d x <= 0` at every `x` with `x_i^2 + x_j^2 <= 1`
--   (in particular all `|x| <= 1` in `Z^d`), and `16 g_d(x) >= -4 x_i^2 - 10 x_i x_j - 4 x_j^2` at every `x` with
--   `x_i^2 + x_j^2 <= 4` (in particular all `|x| <= 2` in `Z^d`), proving exact unimprovability of `c < 1/4`
--   for pairwise wedge barriers in EVERY dimension `d >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SandpileSharpHessianExt.cylindrical_W1_sharpness_all_d` from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L957-L985

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.cylindrical_W1_sharpness_all_d
    {d : Nat} (i j : Fin d) (hij : i ≠ j) :
    let fW1 : Int × Int → Int := fun p => gW1 p.1 p.2
    let g_d : (Fin d → Int) → Int := cylLift i j fW1
    (g_d (zeroVec d) = 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 1 → discLapD g_d x ≤ 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 4 →
      -4 * x i * x i - 10 * x i * x j - 4 * x j * x j ≤ 16 * g_d x) := by sorry
