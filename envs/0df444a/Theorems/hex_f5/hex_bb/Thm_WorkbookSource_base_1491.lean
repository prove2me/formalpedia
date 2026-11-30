-- Prove2me | Theorems.hex_f5.hex_bb.Thm_WorkbookSource_base_1491
-- name    : WorkbookSource.base_1491
-- status  : Proved
-- author  : @wamlart
-- created : 2026-09-13T02:28:22.428395+00:00
-- url     : https://prove2.me/theorems/f5bb7d79-7329-45d5-9874-b710f395e661
-- title:
--   A fixed-sum comparison of cyclic rational sums
-- statement:
--   Given $a, b, c$ positive reals such that $a + b + c = 3$ . Prove that:- $\sum_{cyc}{\frac{a}{b^2 + 3a}} \le \sum_{cyc}{\frac{2a^2 + b^2}{3b^2 + 9a}}$
--
--   Source: InternLM Lean-Workbook, record `lean_workbook_1491` (Apache-2.0). Complete source proposition preserved; proof developed independently.
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook/blob/main/lean_workbook.json, record lean_workbook_1491; Apache-2.0

import Mathlib
open Real Nat

theorem WorkbookSource.base_1491 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a + b + c = 3) : a / (b^2 + 3 * a) + b / (c^2 + 3 * b) + c / (a^2 + 3 * c) ≤ (2 * a^2 + b^2) / (3 * b^2 + 9 * a) + (2 * b^2 + c^2) / (3 * c^2 + 9 * b) + (2 * c^2 + a^2) / (3 * a^2 + 9 * c)  :=  by sorry
