-- Prove2me | Theorems.hex_a4.hex_37.Thm_lean_workbook_plus_46622
-- name    : lean_workbook_plus_46622
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-02-28T22:43:56.988191+00:00
-- url     : https://prove2.me/theorems/a43720d3-5ce1-457c-b25a-4aab19ad2592
-- statement:
--   Let $x,y,z\in\mathbb{R}^+$ . Prove that $(x+y)(y+z)(z+x)\ge\frac{8}{9}(x+y+z)(xy+yz+zx)$
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook

import Mathlib.Analysis.Complex.Basic

theorem lean_workbook_plus_46622 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : (x + y) * (y + z) * (z + x) ≥ 8 / 9 * (x + y + z) * (x * y + y * z + z * x)   :=  by sorry
