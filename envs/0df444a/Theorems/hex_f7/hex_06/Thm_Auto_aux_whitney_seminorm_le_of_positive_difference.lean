-- Prove2me | Theorems.hex_f7.hex_06.Thm_Auto_aux_whitney_seminorm_le_of_positive_difference
-- name    : Auto.aux_whitney_seminorm_le_of_positive_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:48.234132+00:00
-- url     : https://prove2.me/theorems/f70665b5-a59f-5ebf-99f0-ea842c74e505
-- title:
--   Auto: aux whitney seminorm le of positive difference
-- statement:
--   The Auto construction uses the aux whitney seminorm le of positive difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4994-L5116
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4994-L5116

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

theorem Auto.aux_whitney_seminorm_le_of_positive_difference {n : ℕ} (hn : 2 ≤ n)
    (M0 M1 : KernelSequence 1)
    (hM0 : ∀ j : ℤ, MemW0 (M0 j))
    (hM1 : ∀ j : ℤ, MemW0 (M1 j))
    (hpos : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega)
        (fun y => M0 j y - M1 j y) (fun i => F i))
    (hpos1 : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega) (M1 j) (fun i => F i)) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => M0 j y - M1 j y) ≤
        kernelSequenceSeminorm n 1 (by omega) (by omega) M0 := by sorry
