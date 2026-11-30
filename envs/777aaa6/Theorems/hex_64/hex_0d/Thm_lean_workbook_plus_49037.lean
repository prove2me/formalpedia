-- Prove2me | Theorems.hex_64.hex_0d.Thm_lean_workbook_plus_49037
-- name    : lean_workbook_plus_49037
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-02-28T22:43:57.108955+00:00
-- url     : https://prove2.me/theorems/640d7e4b-dafb-4ba1-9b3f-bb4c31b71260
-- statement:
--   Let $a+b\geq 0$ . Prove that $a^2+3a+7b^2+6b+5ab\geq -\frac{3}{4}$
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook

import Mathlib.Analysis.Complex.Basic

theorem lean_workbook_plus_49037 (a b : ℝ) (hab : a + b ≥ 0) : a^2 + 3*a + 7*b^2 + 6*b + 5*a*b ≥ -3/4   :=  by sorry
