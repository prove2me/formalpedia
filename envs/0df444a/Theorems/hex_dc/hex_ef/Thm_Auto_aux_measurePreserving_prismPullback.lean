-- Prove2me | Theorems.hex_dc.hex_ef.Thm_Auto_aux_measurePreserving_prismPullback
-- name    : Auto.aux_measurePreserving_prismPullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:27.007908+00:00
-- url     : https://prove2.me/theorems/dcef272c-a249-439d-b9a1-64fdae9995d3
-- title:
--   Auto: aux measure Preserving prism Pullback
-- statement:
--   Every affine map $\pi_{h,i}$ in the prism Brascamp--Lieb proof is Haar preserving.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1596-L1657
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1596-L1657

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

theorem Auto.aux_measurePreserving_prismPullback (n k : ℕ) (hkn : k ≤ n)
    (h : Fin k → Fin 2) (i : Fin (n - k + 1)) (u : RealVector k) (s : ℝ) :
    MeasurePreserving (aux_prismPullback n k hkn h i u s) volume volume := by sorry
