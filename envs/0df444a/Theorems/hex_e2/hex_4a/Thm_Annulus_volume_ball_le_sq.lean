-- Prove2me | Theorems.hex_e2.hex_4a.Thm_Annulus_volume_ball_le_sq
-- name    : Annulus.volume_ball_le_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:45.14454+00:00
-- url     : https://prove2.me/theorems/e24a3952-166c-57e6-9a55-201141d408e3
-- title:
--   Annulus: volume ball le sq
-- statement:
--   A ball in the plane has area at most that of the circumscribed square.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L53-L66
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L53-L66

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

theorem Annulus.volume_ball_le_sq (z : Plane) (r : ℝ) :
    volume (ball z r) ≤ ENNReal.ofReal (4 * r ^ 2) := by sorry
