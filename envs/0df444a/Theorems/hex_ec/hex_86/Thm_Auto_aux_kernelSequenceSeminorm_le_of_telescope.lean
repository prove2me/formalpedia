-- Prove2me | Theorems.hex_ec.hex_86.Thm_Auto_aux_kernelSequenceSeminorm_le_of_telescope
-- name    : Auto.aux_kernelSequenceSeminorm_le_of_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:35.830724+00:00
-- url     : https://prove2.me/theorems/ec86d402-4bac-57f3-a61d-1f5b9cf95a40
-- title:
--   Auto: aux kernel Sequence Seminorm le of telescope
-- statement:
--   A telescoping kernel sequence is controlled by two uniformly `L¹`-bounded
--   boundary terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1346-L1405
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1346-L1405

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_kernelSequenceSeminorm_le_of_telescope
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (B : ℤ → MKernel k) (M : KernelSequence k)
    (hB : ∀ j, MemW0 (B j))
    (hBnorm : ∀ j, eLpNorm (B j) 1 volume ≤ ENNReal.ofReal C)
    (htel : ∀ J y, (∑ j ∈ Finset.range J, M (j : ℤ) y) =
      B (-1) y - B ((J : ℤ) - 1) y) :
    kernelSequenceSeminorm n k hk hkn M ≤ ENNReal.ofReal (2 * C) := by sorry
