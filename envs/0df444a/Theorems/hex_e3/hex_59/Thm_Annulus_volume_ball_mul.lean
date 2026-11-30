-- Prove2me | Theorems.hex_e3.hex_59.Thm_Annulus_volume_ball_mul
-- name    : Annulus.volume_ball_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:11.878877+00:00
-- url     : https://prove2.me/theorems/e359a91c-e773-415b-b415-d27dfdde6462
-- title:
--   Annulus: volume ball mul
-- statement:
--   The Annulus construction uses the volume ball mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L47-L50
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L47-L50

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.volume_ball_mul (z : Plane) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    volume (ball z (r * s)) = ENNReal.ofReal (r ^ 2) * volume (ball z s) := by sorry
