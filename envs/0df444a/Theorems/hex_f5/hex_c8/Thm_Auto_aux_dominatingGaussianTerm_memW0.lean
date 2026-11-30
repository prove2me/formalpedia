-- Prove2me | Theorems.hex_f5.hex_c8.Thm_Auto_aux_dominatingGaussianTerm_memW0
-- name    : Auto.aux_dominatingGaussianTerm_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:04:50.893698+00:00
-- url     : https://prove2.me/theorems/f5c8560f-cb1a-56c4-9849-b842fa987f01
-- title:
--   Auto: aux dominating Gaussian Term mem W0
-- statement:
--   Each Gaussian term in a domination series is a Wiener function.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L628-L634
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L628-L634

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

theorem Auto.aux_dominatingGaussianTerm_memW0 (p : SequencePair)
    (hp : ∀ r : Fin 2, SpacedSequence (p r)) (u : Fin 2) (j : ℤ) :
    MemW0 (aux_dominatingGaussianTerm p u j) := by sorry
