-- Prove2me | Theorems.hex_e6.hex_6e.Thm_Auto_aux_inductPositiveTerms_increaseBase_le_tsum_gaussianPartialTerm
-- name    : Auto.aux_inductPositiveTerms.increaseBase_le_tsum_gaussianPartialTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:08.709133+00:00
-- url     : https://prove2.me/theorems/e66e90e7-62ce-57a6-869d-7d0ace008e4c
-- title:
--   aux induct Positive Terms: increase Base le tsum gaussian Partial Term
-- statement:
--   The aux induct Positive Terms construction uses the increase Base le tsum gaussian Partial Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1412-L1455
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1412-L1455

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.increaseBase_le_tsum_gaussianPartialTerm {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    increaseBase γ hkn i ι j x ≤
      ∑' N : ℕ, gaussianPartialTerm γ i ι w C N j x := by sorry
