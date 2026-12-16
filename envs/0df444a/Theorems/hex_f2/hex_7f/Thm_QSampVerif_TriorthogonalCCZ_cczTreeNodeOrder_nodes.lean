-- Prove2me | Theorems.hex_f2.hex_7f.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodes
-- name    : QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_nodes
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:30:20.11789+00:00
-- url     : https://prove2.me/theorems/f27f8548-1f95-5e49-8c9f-ff4bc161b8dc
-- title:
--   Geometric count of internal CCZ distillation blocks
-- statement:
--   Let $N_d$ be the length of the bottom-up internal-node schedule of the complete 14-ary tree of depth $d$, with the root at level zero. For every nonnegative integer $d$,
--
--   $$13N_d+1=14^d.$$
--
--   This is the exact block budget for the public CCZ distillation schedule, including depth zero.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L99-L106

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean.
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_nodes (depth : ℕ) : 13 * (cczTreeNodeOrder depth).length + 1 = 14^depth := by sorry
