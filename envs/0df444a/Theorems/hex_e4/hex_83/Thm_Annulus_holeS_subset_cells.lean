-- Prove2me | Theorems.hex_e4.hex_83.Thm_Annulus_holeS_subset_cells
-- name    : Annulus.holeS_subset_cells
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:55.559243+00:00
-- url     : https://prove2.me/theorems/e4838683-5606-56a0-92a5-619d6b506499
-- title:
--   Annulus: hole S subset cells
-- statement:
--   The Annulus construction uses the hole S subset cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L149-L162
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L149-L162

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
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.holeS_subset_cells (P : ι → Plank) (S : Finset ι) :
    holeS P S ⊆ ⋃ A ∈ S.powerset, cell P S A := by sorry
