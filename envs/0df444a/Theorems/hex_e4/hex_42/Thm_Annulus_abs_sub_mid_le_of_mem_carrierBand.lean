-- Prove2me | Theorems.hex_e4.hex_42.Thm_Annulus_abs_sub_mid_le_of_mem_carrierBand
-- name    : Annulus.abs_sub_mid_le_of_mem_carrierBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:57.640969+00:00
-- url     : https://prove2.me/theorems/e4423a5c-64a9-42f8-a7db-e2d75312d514
-- title:
--   Annulus: abs sub mid le of mem carrier Band
-- statement:
--   The Annulus construction uses the abs sub mid le of mem carrier Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L34-L38
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L34-L38

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.abs_sub_mid_le_of_mem_carrierBand {Q : Plank} {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Plane}
    (hx : x ∈ carrierBand Q σ h) : |inner ℝ x Q.n - Q.mid| ≤ h := by sorry
