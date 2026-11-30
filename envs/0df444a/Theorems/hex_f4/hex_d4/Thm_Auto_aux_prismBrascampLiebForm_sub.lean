-- Prove2me | Theorems.hex_f4.hex_d4.Thm_Auto_aux_prismBrascampLiebForm_sub
-- name    : Auto.aux_prismBrascampLiebForm_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:33.9383+00:00
-- url     : https://prove2.me/theorems/f4d405b3-0be8-4d03-a106-e765bfc36d8d
-- title:
--   Auto: aux prism Brascamp Lieb Form sub
-- statement:
--   Auxiliary for Proposition `Auto.monotonicityK`, formalized as
--   `monotonicityK`.
--   It gives the kernel-linearity identity for the prism Brascamp--Lieb form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9937-L9976
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9937-L9976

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

theorem Auto.aux_prismBrascampLiebForm_sub (n l : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (K₁ K₂ : KKernel l) (hK₁ : MemW0 K₁) (hK₂ : MemW0 K₂)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n l hl hln K₁ (fun i x => F i x) -
      prismBrascampLiebForm n l hl hln K₂ (fun i x => F i x) =
      prismBrascampLiebForm n l hl hln (fun u => K₁ u - K₂ u) (fun i x => F i x) := by sorry
