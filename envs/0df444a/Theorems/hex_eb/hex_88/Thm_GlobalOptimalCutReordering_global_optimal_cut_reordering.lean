-- Prove2me | Theorems.hex_eb.hex_88.Thm_GlobalOptimalCutReordering_global_optimal_cut_reordering
-- name    : GlobalOptimalCutReordering.global_optimal_cut_reordering
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T15:02:54.66616+00:00
-- url     : https://prove2.me/theorems/eb885a22-fed9-5ce3-9e0d-0d21ffd13fd7
-- title:
--   Existence of globally Nisan-optimal ROABP reordering
-- statement:
--   Open algebraic existence candidate over any field. For an explicitly given n-layer ROABP with individual layer degree at most d and width at most w, and any target variable order at Kendall distance K, there exists a reordered ROABP computing the same formal polynomial. For a nonzero polynomial, all its cut widths simultaneously equal the corresponding Nisan prefix/suffix coefficient-matrix ranks and are at most max(1,w)(d+1)^⌊(√(8K+1)−1)/2⌋. For the zero polynomial the representation has width 1, while the mathematical ranks are zero. The n=0 case admits arbitrary constant scalars. This is an existence statement, not an algorithmic running-time or storage theorem, and no proof or originality is claimed.
-- source:
--   Research candidate NOTE:176, source commit cdd65cfb91ed5caa9a103c91955fa52e5f927b69.

import Definitions.hex_82.hex_27.Def_Def_GlobalOptimalCutReordering

theorem GlobalOptimalCutReordering.global_optimal_cut_reordering : GlobalOptimalCutReordering.GlobalOptimalCutReorderingStatement := by sorry
