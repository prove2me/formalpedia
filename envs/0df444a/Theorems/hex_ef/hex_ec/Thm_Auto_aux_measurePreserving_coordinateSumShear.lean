-- Prove2me | Theorems.hex_ef.hex_ec.Thm_Auto_aux_measurePreserving_coordinateSumShear
-- name    : Auto.aux_measurePreserving_coordinateSumShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:29:03.851039+00:00
-- url     : https://prove2.me/theorems/efec5493-1af6-5dfa-accc-86a988f24268
-- title:
--   Auto: aux measure Preserving coordinate Sum Shear
-- statement:
--   The determinant-one Haar shear which replaces the last scalar coordinate by
--   that coordinate minus the sum of the preceding ones.  It is the nontrivial
--   measure-preserving step in the `M`-to-`K` change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L46-L61
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L46-L61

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

theorem Auto.aux_measurePreserving_coordinateSumShear (d : ℕ) :
    MeasurePreserving
      (fun q : RealVector d × ℝ => (q.1, q.2 - coordinateSum q.1))
    ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
    ((volume : Measure (RealVector d)).prod (volume : Measure ℝ)) := by sorry
