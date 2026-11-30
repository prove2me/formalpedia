-- Prove2me | Theorems.hex_f9.hex_ce.Thm_Auto_aux_kernelSequenceSeminorm_le_two
-- name    : Auto.aux_kernelSequenceSeminorm_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:31.549435+00:00
-- url     : https://prove2.me/theorems/f9ce603c-1ee0-5e60-ba11-ddb89d661293
-- title:
--   Auto: aux kernel Sequence Seminorm le two
-- statement:
--   A kernel sequence with two unit-`L¹` boundary terms has seminorm at most two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1290-L1340
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1290-L1340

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

theorem Auto.aux_kernelSequenceSeminorm_le_two {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (B : ℤ → MKernel k) (M : KernelSequence k)
    (hB : ∀ j, MemW0 (B j))
    (hBnorm : ∀ j, eLpNorm (B j) 1 volume = 1)
    (htel : ∀ J y, (∑ j ∈ Finset.range J, M (j : ℤ) y) =
      B (-1) y - B ((J : ℤ) - 1) y) :
    kernelSequenceSeminorm n k hk hkn M ≤ 2 := by sorry
