-- Prove2me | Theorems.hex_f4.hex_88.Thm_lean_workbook_plus_3709
-- name    : lean_workbook_plus_3709
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-02-28T22:43:55.143455+00:00
-- url     : https://prove2.me/theorems/f4887e71-b5c2-4f5c-986e-287c164b91e8
-- statement:
--   Let a,b,c>0. Prove that \n $ 3( a^{2} +b^{2} +c^{2})( a^{2}b^{2} +b^{2}c^{2}+c^{2}a^{2})\geq ( a^{2} + ab+b^{2})(b^{2}+bc +c^{2}) ( a^{2} + ac+c^{2})$
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook

import Mathlib.Analysis.Complex.Basic

theorem lean_workbook_plus_3709 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3 * (a^2 + b^2 + c^2) * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2) ≥ (a^2 + a * b + b^2) * (b^2 + b * c + c^2) * (a^2 + a * c + c^2)   :=  by sorry
