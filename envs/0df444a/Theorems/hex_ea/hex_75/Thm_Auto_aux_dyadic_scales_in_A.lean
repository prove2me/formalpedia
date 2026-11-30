-- Prove2me | Theorems.hex_ea.hex_75.Thm_Auto_aux_dyadic_scales_in_A
-- name    : Auto.aux_dyadic_scales_in_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:36.479736+00:00
-- url     : https://prove2.me/theorems/ea75536e-db37-582c-a157-dd1fdfcc66ac
-- title:
--   Auto: aux dyadic scales in A
-- statement:
--   Coordinatewise dyadic dilation preserves membership in the spaced-sequence class.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6145-L6151
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6145-L6151

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_dyadic_scales_in_A
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r)) :
    ∀ b ∈ B, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence (fun k => (2 : ℝ) ^ (m r) * p b r k) := by sorry
