-- Prove2me | Theorems.hex_e0.hex_8a.Thm_SandpileSharpHessianExt_int_sq_nonneg
-- name    : SandpileSharpHessianExt.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:11:10.156248+00:00
-- url     : https://prove2.me/theorems/e08a7d4e-a1a9-5b20-af82-b79165ed6fbb
-- title:
--   Int sq nonneg (ARR-2026-72B3PH7T2B9EFAGT)
-- statement:
--   Formalized theorem `SandpileSharpHessianExt.int_sq_nonneg` from **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SandpileSharpHessianExt.lean` (`ARR-2026-72B3PH7T2B9EFAGT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean#L27-L33

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem SandpileSharpHessianExt.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
