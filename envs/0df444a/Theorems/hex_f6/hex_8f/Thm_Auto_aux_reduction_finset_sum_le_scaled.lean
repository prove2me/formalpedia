-- Prove2me | Theorems.hex_f6.hex_8f.Thm_Auto_aux_reduction_finset_sum_le_scaled
-- name    : Auto.aux_reduction_finset_sum_le_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:24.04261+00:00
-- url     : https://prove2.me/theorems/f68fcc57-7d4b-5b83-a30d-49b3a4559bcb
-- title:
--   Auto: aux reduction finset sum le scaled
-- statement:
--   Scale a finite family of occurrence estimates by a common nonnegative
--   coefficient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2791-L2799
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2791-L2799

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_finset_sum_le_scaled {α : Type*} (Q : Finset α)
    (f g : α → ℝ) (C : ℝ)
    (h : ∀ q ∈ Q, f q ≤ C * g q) :
    (∑ q ∈ Q, f q) ≤ C * ∑ q ∈ Q, g q := by sorry
