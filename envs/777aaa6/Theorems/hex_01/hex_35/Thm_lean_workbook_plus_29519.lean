-- Prove2me | Theorems.hex_01.hex_35.Thm_lean_workbook_plus_29519
-- name    : lean_workbook_plus_29519
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-02-28T22:43:56.140359+00:00
-- url     : https://prove2.me/theorems/0135bd8a-67c8-4e31-a5ce-e5cc0ce1ec73
-- statement:
--   Let $x,y,z>0$ , Prove \n\n $\sum_{cyc}x^3y^3\geq \sum_{cyc}x^3y^2z$
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook

import Mathlib.Analysis.Complex.Basic

theorem lean_workbook_plus_29519 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x^3 * y^3 + y^3 * z^3 + z^3 * x^3 >= x^3 * y^2 * z + y^3 * z^2 * x + z^3 * x^2 * y   :=  by sorry
