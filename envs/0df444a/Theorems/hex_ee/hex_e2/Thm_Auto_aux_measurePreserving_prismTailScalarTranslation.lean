-- Prove2me | Theorems.hex_ee.hex_e2.Thm_Auto_aux_measurePreserving_prismTailScalarTranslation
-- name    : Auto.aux_measurePreserving_prismTailScalarTranslation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:03.343003+00:00
-- url     : https://prove2.me/theorems/eee20e57-f0bc-40fd-a721-1485ba6d6be5
-- title:
--   Auto: aux measure Preserving prism Tail Scalar Translation
-- statement:
--   The scalar translation in a fixed prism tail fibre.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1339-L1350
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1339-L1350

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

theorem Auto.aux_measurePreserving_prismTailScalarTranslation (k d : ℕ)
    (a : RealVector k) :
    MeasurePreserving
      (fun p : ℝ × RealVector d =>
        (p.1 - coordinateSum a - coordinateSum p.2, p.2)) volume volume := by sorry
