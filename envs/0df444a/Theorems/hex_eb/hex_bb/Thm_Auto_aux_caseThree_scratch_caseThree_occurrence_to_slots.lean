-- Prove2me | Theorems.hex_eb.hex_bb.Thm_Auto_aux_caseThree_scratch_caseThree_occurrence_to_slots
-- name    : Auto.aux_caseThree.scratch_caseThree_occurrence_to_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:55:46.589453+00:00
-- url     : https://prove2.me/theorems/ebbb6729-4442-5c00-8b1e-015e25c556e1
-- title:
--   aux case Three: scratch case Three occurrence to slots
-- statement:
--   A single H-package occurrence and a single central rho scale are bounded by its
--   three exact Case-3 slots, uniformly in the occurrence orientation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13433-L13506
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13433-L13506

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
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_occurrence_to_slots
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) :
    (∫ p : ℝ, scaledBracketBump 2 (lam j) p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r := by sorry
