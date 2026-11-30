-- Prove2me | Theorems.hex_e0.hex_16.Thm_Auto_aux_caseOne_kernelBracketProduct_integrable
-- name    : Auto.aux_caseOne_kernelBracketProduct_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:22:32.145186+00:00
-- url     : https://prove2.me/theorems/e0164aa9-6734-4127-9dac-1a0485ef64b0
-- title:
--   Auto: aux case One kernel Bracket Product integrable
-- statement:
--   Each one-dimensional slice of an H-package bracket product is integrable.
--   This is the only integrability input needed to pass from the pointwise H bound
--   to the finite sum of occurrence integrals.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7152-L7200
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7152-L7200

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

theorem Auto.aux_caseOne_kernelBracketProduct_integrable
    (q : SequencePair × Fin 2) (j : ℤ) (w₁ : ℝ)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1)) :
    Integrable (fun p : ℝ => aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by sorry
