-- Prove2me | Theorems.hex_ec.hex_37.Thm_UnitaryProducts_PaperProof_clock_profile_cell_split
-- name    : UnitaryProducts.PaperProof.clock_profile_cell_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:12.81137+00:00
-- url     : https://prove2.me/theorems/ec37f6d3-f5ea-5b9d-ab01-3de39733a601
-- title:
--   Paper Proof: clock profile cell split
-- statement:
--   Theorem 4.2 residual computation's literal floor split: each of the `T` unit intervals
--   contributes one full profile integral. This also covers `T = 1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L77-L97
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L77-L97

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.clock_profile_cell_split (T : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, f (t - clock t)) =
      ∑ k ∈ Finset.range T,
        ((∫ t in (k : ℝ)..(k + 1 / 2), f (t - k)) +
         (∫ t in ((k : ℝ) + 1 / 2)..(k + 1), f (t - k - 1))) ∧
    (∫ t in (0 : ℝ)..T, f (t - clock t)) =
      (T : ℝ) * ∫ u in (-(1 / 2) : ℝ)..(1 / 2), f u := by sorry
