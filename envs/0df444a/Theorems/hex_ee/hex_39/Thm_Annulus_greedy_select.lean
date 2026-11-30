-- Prove2me | Theorems.hex_ee.hex_39.Thm_Annulus_greedy_select
-- name    : Annulus.greedy_select
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:04.173827+00:00
-- url     : https://prove2.me/theorems/ee395b4a-7deb-56d0-9c09-09a0f396289c
-- title:
--   Annulus: greedy select
-- statement:
--   A greedy selection: pairwise disjoint members such that every member meets a selected
--   member of at least the same weight.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L189-L221
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L189-L221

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

theorem Annulus.greedy_select {α : Type*} (B : Finset α) (h : α → ℝ) (R : α → Set Plane) :
    ∃ V ⊆ B, (↑V : Set α).PairwiseDisjoint R ∧
      ∀ k ∈ B, ∃ j ∈ V, h k ≤ h j ∧ (j = k ∨ (R j ∩ R k).Nonempty) := by sorry
