-- Prove2me | Theorems.hex_e9.hex_f4.Thm_Annulus_countF_pieceFam_le
-- name    : Annulus.countF_pieceFam_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:59.611455+00:00
-- url     : https://prove2.me/theorems/e9f46448-6a82-51c2-bf51-f26e1e6db244
-- title:
--   Annulus: count F piece Fam le
-- statement:
--   Off the boundary lines, the counting function of the pieces is bounded by the counting
--   function of the original family plus the indicators of the extra regions.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L209-L240
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L209-L240

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.countF_pieceFam_le (P : ι → Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : ∀ i, ∀ j : ℕ, inner ℝ x (P i).n ≠ (P i).mid - nPieces (P i) w * w / 2 + j * w) :
    (countF (pieceFam P hw) x : ℝ≥0∞) ≤
      countF P x + ∑ i, (enlarged (P i) w \ (P i).carrier).indicator 1 x := by sorry
