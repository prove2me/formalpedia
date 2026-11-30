-- Prove2me | Theorems.hex_ec.hex_3a.Thm_Auto_aux_measurePreserving_prismTailScalarAffine
-- name    : Auto.aux_measurePreserving_prismTailScalarAffine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:00.546239+00:00
-- url     : https://prove2.me/theorems/ec3a1c63-a2cd-41b5-9b5a-73e3bdb4531d
-- title:
--   Auto: aux measure Preserving prism Tail Scalar Affine
-- statement:
--   The scalar affine replacement in a fixed prism tail fibre.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1477-L1484
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1477-L1484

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

theorem Auto.aux_measurePreserving_prismTailScalarAffine (k d : ℕ) (s : ℝ)
    (a : RealVector k) :
    MeasurePreserving
      (fun p : ℝ × RealVector d =>
        (s - coordinateSum a - coordinateSum p.2 - p.1, p.2)) volume volume := by sorry
