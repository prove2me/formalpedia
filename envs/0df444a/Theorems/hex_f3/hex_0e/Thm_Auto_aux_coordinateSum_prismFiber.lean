-- Prove2me | Theorems.hex_f3.hex_0e.Thm_Auto_aux_coordinateSum_prismFiber
-- name    : Auto.aux_coordinateSum_prismFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:09:36.962194+00:00
-- url     : https://prove2.me/theorems/f30ec3a6-5f98-5869-8dc2-2e2fa836e088
-- title:
--   Auto: aux coordinate Sum prism Fiber
-- statement:
--   The coordinate sum of the prism fibre is the distinguished scalar minus the base sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L916-L919
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L916-L919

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

theorem Auto.aux_coordinateSum_prismFiber {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    coordinateSum (aux_prismFiber s a t) = s - coordinateSum a := by sorry
