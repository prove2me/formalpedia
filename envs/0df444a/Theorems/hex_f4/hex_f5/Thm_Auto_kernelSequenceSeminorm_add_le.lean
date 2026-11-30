-- Prove2me | Theorems.hex_f4.hex_f5.Thm_Auto_kernelSequenceSeminorm_add_le
-- name    : Auto.kernelSequenceSeminorm_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:16:13.217319+00:00
-- url     : https://prove2.me/theorems/f4f53d08-4272-59a9-bcfc-f178c2434ee4
-- title:
--   Auto: kernel Sequence Seminorm add le
-- statement:
--   The kernel-sequence seminorm is subadditive on Wiener kernel sequences.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3064-L3172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3064-L3172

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

theorem Auto.kernelSequenceSeminorm_add_le {n k : Nat} (hk : 1 <= k) (hkn : k <= n)
    (M N : KernelSequence k) (hM : MemKernelSequence k M) (hN : MemKernelSequence k N) :
    kernelSequenceSeminorm n k hk hkn (fun j y => M j y + N j y) <=
      kernelSequenceSeminorm n k hk hkn M + kernelSequenceSeminorm n k hk hkn N := by sorry
