-- Prove2me | Theorems.hex_f8.hex_e2.Thm_OpenAISunflowersSharpExt_optimal_strip_margin_inscribed_rectangle
-- name    : OpenAISunflowersSharpExt.optimal_strip_margin_inscribed_rectangle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:59:20.14045+00:00
-- url     : https://prove2.me/theorems/f8e2f29d-e79c-5603-aea3-eeb12064e696
-- title:
--   Optimal strip margin inscribed rectangle: Homogenized single-square optimality law for inscribed confocal-ellipse rectangles (Theorem 2.4):
-- statement:
--   Homogenized single-square optimality law for inscribed confocal-ellipse rectangles (Theorem 2.4):
--       for all integers `zn, D` (representing `z_tilde = zn / D`):
--       1. `D^4 - 4 * zn^2 * (D^2 - zn^2) = (D^2 - 2 * zn^2)^2`,
--       2. `4 * zn^2 * (D^2 - zn^2) <= D^4`,
--       3. Equality holds if and only if `2 * zn^2 = D^2` (i.e. `z_tilde^2 = 1/2`),
--       4. At the baseline `2 * zn = D` (`z_tilde = 1/2`), the normalized squared efficiency is
--          exactly `3/4` of peak (`4 * (4 * zn^2 * (D^2 - zn^2)) = 3 * D^4`, squared-area ratio `4/3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OpenAISunflowersSharpExt.optimal_strip_margin_inscribed_rectangle` from `lean/OpenAISunflowersSharpExt.lean` (`ARR-2026-7Z5VMWEW9M92PT7F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-Shell Barrier), Equality-Filter Trade-Off", AIRR.SCIENCE record ARR-2026-7Z5VMWEW9M92PT7F, https://airr.science/papers/ARR-2026-7Z5VMWEW9M92PT7F/ (DOI: 10.5281/zenodo.24731862) â€” lean/OpenAISunflowersSharpExt.lean#L140-L180

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem OpenAISunflowersSharpExt.optimal_strip_margin_inscribed_rectangle (zn D : Int) :
    ((D * D) * (D * D) - 4 * (zn * zn) * (D * D - zn * zn)
      = (D * D - 2 * (zn * zn)) * (D * D - 2 * (zn * zn))) ∧
    (4 * (zn * zn) * (D * D - zn * zn) ≤ (D * D) * (D * D)) ∧
    (4 * (zn * zn) * (D * D - zn * zn) = (D * D) * (D * D) ↔ 2 * (zn * zn) = D * D) ∧
    (2 * zn = D → 4 * (4 * (zn * zn) * (D * D - zn * zn)) = 3 * ((D * D) * (D * D))) := by sorry
