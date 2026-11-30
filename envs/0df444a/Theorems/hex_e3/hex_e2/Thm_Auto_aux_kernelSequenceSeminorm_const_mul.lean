-- Prove2me | Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
-- name    : Auto.aux_kernelSequenceSeminorm_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:04:43.675853+00:00
-- url     : https://prove2.me/theorems/e3e2e48b-913d-53a2-9b95-c75d8e63caa5
-- title:
--   Auto: aux kernel Sequence Seminorm const mul
-- statement:
--   The kernel-sequence seminorm is homogeneous under a nonnegative scalar.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L263-L312
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L263-L312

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

theorem Auto.aux_kernelSequenceSeminorm_const_mul {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (c : ℝ) (hc : 0 ≤ c) (M : KernelSequence k) :
    kernelSequenceSeminorm n k hk hkn (fun j y => c * M j y) =
      ENNReal.ofReal c * kernelSequenceSeminorm n k hk hkn M := by sorry
