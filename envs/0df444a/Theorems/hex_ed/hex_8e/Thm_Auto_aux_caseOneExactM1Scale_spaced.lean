-- Prove2me | Theorems.hex_ed.hex_8e.Thm_Auto_aux_caseOneExactM1Scale_spaced
-- name    : Auto.aux_caseOneExactM1Scale_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:40:01.959829+00:00
-- url     : https://prove2.me/theorems/ed8e6b69-0ad8-51cf-bdd3-c196f104dbd2
-- title:
--   Auto: aux case One Exact M1 Scale spaced
-- statement:
--   The Auto construction uses the aux case One Exact M1 Scale spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3766-L3773
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3766-L3773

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

theorem Auto.aux_caseOneExactM1Scale_spaced (q : SequencePair × Fin 2)
    (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) :
    SpacedSequence (aux_caseOneExactM1Scale q) := by sorry
