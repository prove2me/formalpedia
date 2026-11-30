-- Prove2me | Theorems.hex_df.hex_54.Thm_Annulus_Plank_norm_sub_crossPt_le
-- name    : Annulus.Plank.norm_sub_crossPt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:36.655345+00:00
-- url     : https://prove2.me/theorems/df54a0bd-f73a-5f38-9da1-8f105f99d22e
-- title:
--   Plank: norm sub cross Pt le
-- statement:
--   A point close to two nonparallel center lines is close to their crossing point.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L49-L80
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L49-L80

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank

theorem Annulus.Plank.norm_sub_crossPt_le {P Q : Plank} (h : P.ang Q ≠ 0) {x : Plane} {δ : ℝ}
    (hP : |inner ℝ x P.n - P.mid| ≤ δ) (hQ : |inner ℝ x Q.n - Q.mid| ≤ δ) :
    ‖x - P.crossPt Q‖ ≤ δ + 2 * δ / |inner ℝ (J P.n) Q.n| := by sorry
