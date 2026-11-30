-- Prove2me | Theorems.hex_f5.hex_f7.Thm_Auto_aux_caseOne_slot_sum_gaussian_majorant
-- name    : Auto.aux_caseOne_slot_sum_gaussian_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:33:34.809498+00:00
-- url     : https://prove2.me/theorems/f5f707f5-4957-5f67-ae11-fd7ad207b568
-- title:
--   Auto: aux case One slot sum gaussian majorant
-- statement:
--   The Auto construction uses the aux case One slot sum gaussian majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7763-L7814
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7763-L7814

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

theorem Auto.aux_caseOne_slot_sum_gaussian_majorant {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ caseOneB,
      aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ caseOneB,
            aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
              (caseOneOrientation γ ι i b) j v := by sorry
