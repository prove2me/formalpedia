-- Prove2me | Theorems.hex_ff.hex_0f.Thm_Auto_aux_positivityCubePairEquiv_apply
-- name    : Auto.aux_positivityCubePairEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:57.924133+00:00
-- url     : https://prove2.me/theorems/ff0fce90-90f4-4bbc-9331-ee24eefc3e3f
-- title:
--   Auto: aux positivity Cube Pair Equiv apply
-- statement:
--   Auxiliary pointwise formula for `aux_positivityCubePairEquiv`.  Keeping this
--   formula opaque prevents unnecessary unfolding of the coordinate equivalences
--   in the raw prism integrand calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9688-L9692
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9688-L9692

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

theorem Auto.aux_positivityCubePairEquiv_apply (k : ℕ) (i : Fin (k + 1))
    (y : RealVector (k + 1) × RealVector (k + 1)) :
    aux_positivityCubePairEquiv k i y =
      (aux_positivityCoordinatePerm k i y.1, aux_positivityCoordinatePerm k i y.2) := by sorry
