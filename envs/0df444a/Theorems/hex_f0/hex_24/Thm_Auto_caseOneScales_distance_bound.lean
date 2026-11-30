-- Prove2me | Theorems.hex_f0.hex_24.Thm_Auto_caseOneScales_distance_bound
-- name    : Auto.caseOneScales_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:56:04.13573+00:00
-- url     : https://prove2.me/theorems/f02485e9-00c5-5f87-8b40-807010ad0129
-- title:
--   Auto: case One Scales distance bound
-- statement:
--   The dyadically rescaled slot data satisfies exactly the witness distance field.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5388-L5433
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5388-L5433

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

theorem Auto.caseOneScales_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1)
    (b : ℕ) (m : Fin 2 → ℕ) :
    sequencePairDistance (caseOneScales γ ι i b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ) := by sorry
