-- Prove2me | Theorems.hex_ea.hex_d0.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_primitive_occurrence_integrable
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_primitive_occurrence_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:09:22.488417+00:00
-- url     : https://prove2.me/theorems/ead019de-560e-5b89-ba06-bd2a1bf61fd2
-- title:
--   Scratch Case2 Cohesive: scratch case Two primitive occurrence integrable
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two primitive occurrence integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10911-L10957
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10911-L10957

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_primitive_occurrence_integrable
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam A : ℝ) (R : ℝ → ℝ)
    (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlam : 0 < lam) (hA : 0 ≤ A) (hRcont : Continuous R)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p) :
    Integrable (fun p : ℝ => |R p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) := by sorry
