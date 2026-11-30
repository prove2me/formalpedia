-- Prove2me | Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le
-- name    : Auto.aux_kernelSequenceSeminorm_finset_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:30:44.007137+00:00
-- url     : https://prove2.me/theorems/df132022-da1c-5d74-93e9-eb46cd2d0ddd
-- title:
--   Auto: aux kernel Sequence Seminorm finset sum le
-- statement:
--   Finite subadditivity of the kernel-sequence seminorm.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3175-L3212
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3175-L3212

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_kernelSequenceSeminorm_finset_sum_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Type*} (s : Finset α) (M : α → KernelSequence k)
    (hM : ∀ a ∈ s, MemKernelSequence k (M a)) :
    kernelSequenceSeminorm n k hk hkn (fun j y => ∑ a ∈ s, M a j y) ≤
      ∑ a ∈ s, kernelSequenceSeminorm n k hk hkn (M a) := by sorry
