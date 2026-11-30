-- Prove2me | Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
-- name    : Auto.aux_concatVectorEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:50:51.235854+00:00
-- url     : https://prove2.me/theorems/fe82fc1d-12c3-46a1-87b9-6795791c6a3a
-- title:
--   Auto: aux concat Vector Equiv apply
-- statement:
--   The measurable-equivalence formula agrees with the manuscript's literal concatenation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L763-L802
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L763-L802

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

theorem Auto.aux_concatVectorEquiv_apply (n k : ℕ) (hkn : k ≤ n)
    (u : RealVector k) (v : RealVector (n - k)) :
    aux_concatVectorEquiv n k hkn (u, v) = concatVector n k hkn u v := by sorry
