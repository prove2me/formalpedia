-- Prove2me | Theorems.hex_e1.hex_04.Thm_Auto_aux_integral_product_square_nonnegative
-- name    : Auto.aux_integral_product_square_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:50:59.795755+00:00
-- url     : https://prove2.me/theorems/e104798c-bfaf-5f76-9ed7-76c08e8d3d05
-- title:
--   Auto: aux integral product square nonnegative
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1876-L1894
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1876-L1894

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_integral_product_square_nonnegative
    {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (a : P → ℝ → ℝ)
    (hH : Integrable (fun q : P × (ℝ × ℝ) =>
      a q.1 q.2.1 * a q.1 q.2.2) (μ.prod volume)) :
    0 ≤ ∫ q : P × (ℝ × ℝ), a q.1 q.2.1 * a q.1 q.2.2 ∂(μ.prod volume) := by sorry
