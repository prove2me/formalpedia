-- Prove2me | Theorems.hex_f2.hex_a4.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_spaced
-- name    : Auto.aux_caseThree.scratch_caseThreeExactSlotOf_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:26.042267+00:00
-- url     : https://prove2.me/theorems/f2a4b405-6fff-584a-8b1a-3a8d1acf2312
-- title:
--   aux case Three: scratch case Three Exact Slot Of spaced
-- statement:
--   The aux case Three construction uses the scratch case Three Exact Slot Of spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12727-L12766
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12727-L12766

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
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseThree.scratch_caseThreeExactSlotOf_spaced (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (r : Fin 3) :
    ∀ s : Fin 2, SpacedSequence ((scratch_caseThreeExactSlotOf lam q r).1 s) := by sorry
