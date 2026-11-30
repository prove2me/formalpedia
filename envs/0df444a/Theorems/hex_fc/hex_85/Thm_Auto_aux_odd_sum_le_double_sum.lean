-- Prove2me | Theorems.hex_fc.hex_85.Thm_Auto_aux_odd_sum_le_double_sum
-- name    : Auto.aux_odd_sum_le_double_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:05.274132+00:00
-- url     : https://prove2.me/theorems/fc856e43-4656-5c24-9247-58222d57d329
-- title:
--   Auto: aux odd sum le double sum
-- statement:
--   Odd-indexed partial sums of a nonnegative sequence are bounded by the
--   corresponding doubled prefix.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3364-L3374
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3364-L3374

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_odd_sum_le_double_sum (p : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ p j) (J : ℕ) :
    (∑ j ∈ Finset.range J, p (2 * j + 1)) ≤
      ∑ r ∈ Finset.range (2 * J), p r := by sorry
