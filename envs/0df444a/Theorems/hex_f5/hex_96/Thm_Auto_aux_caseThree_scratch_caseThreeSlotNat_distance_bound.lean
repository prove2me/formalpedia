-- Prove2me | Theorems.hex_f5.hex_96.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_distance_bound
-- name    : Auto.aux_caseThree.scratch_caseThreeSlotNat_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:50:58.063334+00:00
-- url     : https://prove2.me/theorems/f5968aee-c626-5a7c-b15e-52be4d01a9a0
-- title:
--   aux case Three: scratch case Three Slot Nat distance bound
-- statement:
--   The aux case Three construction uses the scratch case Three Slot Nat distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13250-L13265
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13250-L13265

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

theorem Auto.aux_caseThree.scratch_caseThreeSlotNat_distance_bound {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (b : ℕ) :
    sequencePairDistance
      (scratch_caseThreeSlotNat γ i (scratch_caseThreeLambdaMinus γ ι i)
        (scratch_caseThreeLambdaPlus γ ι i) b).1 ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
