-- Prove2me | Theorems.hex_f5.hex_08.Thm_Annulus_equalWidth_overlap
-- name    : Annulus.equalWidth_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:04.310067+00:00
-- url     : https://prove2.me/theorems/f5088625-1975-54d4-a282-638346f73954
-- title:
--   Annulus: equal Width overlap
-- statement:
--   Theorem 6.1 (equal-width overlap estimate).
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L214-L304
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L214-L304

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.equalWidth_overlap (P : ι → Plank) {w r : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hr : 0 < r) (hrρ : r ≤ kRho / 2000) (hwr : w ≤ r / 100) (hsep : AngleSep P w)
    (hH : holeF P ⊆ closedBall 0 r) :
    ENNReal.ofReal (cEq / r) * volume (holeF P) ≤ excessF P := by sorry
