-- Prove2me | Theorems.hex_dd.hex_da.Thm_Auto_aux_caseOne_m1_hminloss_of_distanceBall
-- name    : Auto.aux_caseOne_m1_hminloss_of_distanceBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:17:33.714455+00:00
-- url     : https://prove2.me/theorems/ddda8f50-e355-54d7-8771-03820cc77d62
-- title:
--   Auto: aux case One m1 hminloss of distance Ball
-- statement:
--   The Auto construction uses the aux case One m1 hminloss of distance Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6919-L6956
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6919-L6956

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

theorem Auto.aux_caseOne_m1_hminloss_of_distanceBall {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hpositive : 0 < ι.1.1) (q : SequencePair × Fin 2)
    (hq₀ : SpacedSequence (q.1 0))
    (hqball : q.1 0 ∈ sequenceDistanceBall (γ.scales i 1)
      (geometricDelta γ : WithTop ℕ))
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) :
    ∀ p : ℝ, min 1 (lambda⁻¹ * |p|) ≤
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        Real.sqrt (1 + (q.1 0 j)⁻¹ * |p|) := by sorry
