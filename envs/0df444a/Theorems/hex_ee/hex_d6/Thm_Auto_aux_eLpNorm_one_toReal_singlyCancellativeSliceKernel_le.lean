-- Prove2me | Theorems.hex_ee.hex_d6.Thm_Auto_aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le
-- name    : Auto.aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:19:00.931467+00:00
-- url     : https://prove2.me/theorems/eed6f8e5-f774-45c3-9d23-c2b65c0d1563
-- title:
--   Auto: aux e Lp Norm one to Real singly Cancellative Slice Kernel le
-- statement:
--   The real-valued form of the slice-kernel $L^1$ contraction.  It is the form
--   used after applying `cubeBLInequality` in the B² term of Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4211-L4222
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4211-L4222

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le (k : ℕ)
    (rho : KKernel k) (hrho : MemW0 rho) :
    (eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume).toReal ≤
      (eLpNorm rho 1 volume).toReal := by sorry
