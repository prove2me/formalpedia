-- Prove2me | Theorems.hex_e8.hex_8d.Thm_Auto_aux_concat_cubeCorner_eq_cubeShift
-- name    : Auto.aux_concat_cubeCorner_eq_cubeShift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:09:21.842887+00:00
-- url     : https://prove2.me/theorems/e88d562c-e9bb-5fff-8dbd-c5eb843dfd44
-- title:
--   Auto: aux concat cube Corner eq cube Shift
-- statement:
--   The literal cube corner after the difference substitution is the corresponding
--   translated copy of the base point.  This identifies the manuscript's
--   $F(y^h,x_{[k,n)})$ with $F \circ \pi_h$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L885-L893
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L885-L893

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

theorem Auto.aux_concat_cubeCorner_eq_cubeShift (n k : ℕ) (hkn : k ≤ n)
    (y₀ u : RealVector k) (x : RealVector (n - k)) (h : Fin k → Fin 2) :
    concatVector n k hkn (cubeCorner (y₀, y₀ + u) h) x =
      cubeShift n k hkn h u (concatVector n k hkn y₀ x) := by sorry
