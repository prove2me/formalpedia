-- Prove2me | Theorems.hex_e1.hex_f1.Thm_Auto_aux_coordinateSum_lastCases
-- name    : Auto.aux_coordinateSum_lastCases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:55.27384+00:00
-- url     : https://prove2.me/theorems/e1f1e6f2-b93c-5cbc-9b9a-2cb5258e9e3a
-- title:
--   Auto: aux coordinate Sum last Cases
-- statement:
--   Auxiliary coordinate-sum normalization for the grouped A² change of variables
--   in Proposition `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_singlyCancellativeA2_kernelFactor_comp_coordinates` in the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5343-L5347
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5343-L5347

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

theorem Auto.aux_coordinateSum_lastCases (k : ℕ) (r : ℝ) (y : RealVector k) :
    coordinateSum (Fin.lastCases r (fun i => y i)) = coordinateSum y + r := by sorry
