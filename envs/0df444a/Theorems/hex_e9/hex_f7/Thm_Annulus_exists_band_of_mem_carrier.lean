-- Prove2me | Theorems.hex_e9.hex_f7.Thm_Annulus_exists_band_of_mem_carrier
-- name    : Annulus.exists_band_of_mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:34.212805+00:00
-- url     : https://prove2.me/theorems/e9f73785-90ff-5463-b3fa-bb96e46b00bb
-- title:
--   Annulus: exists band of mem carrier
-- statement:
--   A plank containing `y` contains a half-width band along the line through `y` parallel to
--   its center line, on the side of the center line.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L26-L38
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L26-L38

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.exists_band_of_mem_carrier {Q : Plank} {w : ℝ} (hw : Q.width = w) {y p : Plane}
    (hy : y ∈ Q.carrier) (hp : inner ℝ p Q.n = inner ℝ y Q.n) :
    ∃ ν : Plane, ∃ o : ℝ, (ν = Q.n ∨ ν = -Q.n) ∧ inner ℝ p ν = o ∧
      ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ Q.carrier := by sorry
