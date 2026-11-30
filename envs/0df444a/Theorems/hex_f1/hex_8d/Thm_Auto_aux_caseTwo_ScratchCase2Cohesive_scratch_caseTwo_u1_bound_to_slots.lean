-- Prove2me | Theorems.hex_f1.hex_8d.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u1_bound_to_slots
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u1_bound_to_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:14:56.927285+00:00
-- url     : https://prove2.me/theorems/f18d610f-e060-5200-a9c4-a93992d0e4f7
-- title:
--   Scratch Case2 Cohesive: scratch case Two u1 bound to slots
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two u1 bound to slots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11066-L11074
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11066-L11074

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
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u1_bound_to_slots
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 1)
    (I K : ℝ) (hK : 0 ≤ K)
    (hmain : I ≤ K * aux_kernelBracketProduct q j v) :
    I ≤ K * ∑ s : Fin 5, scratch_caseTwoSlotTerm lam q j v s := by sorry
