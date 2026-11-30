-- Prove2me | Theorems.hex_fa.hex_1f.Thm_Auto_aux_measurePreserving_mToKPoint
-- name    : Auto.aux_measurePreserving_mToKPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:36:25.549117+00:00
-- url     : https://prove2.me/theorems/fa1f3ec1-1072-5aa7-8fe5-20a3170c8aaf
-- title:
--   Auto: aux measure Preserving m To KPoint
-- statement:
--   The literal coordinate map in the definition of `K_k(M)` preserves Haar volume.
--   This packages the determinant-one calculation proved through
--   `aux_mToKFactor` for use in norm transport.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L267-L283
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L267-L283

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

theorem Auto.aux_measurePreserving_mToKPoint (k : ℕ) (hk : 1 ≤ k) :
    MeasurePreserving
      (fun q : (RealVector k × ℝ) × RealVector (k - 1) => mToKPoint k hk q.1 q.2)
      volume volume := by sorry
