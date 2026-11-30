-- Prove2me | Theorems.hex_e3.hex_42.Thm_Auto_aux_geometricDelta_augmentedIncreaseParameters_le
-- name    : Auto.aux_geometricDelta_augmentedIncreaseParameters_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:14.041822+00:00
-- url     : https://prove2.me/theorems/e34219cd-25bb-531a-82f5-87a28148fe56
-- title:
--   Auto: aux geometric Delta augmented Increase Parameters le
-- statement:
--   The augmented parameters have the geometric bound required by Gaussian domination.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L548-L628
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L548-L628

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

theorem Auto.aux_geometricDelta_augmentedIncreaseParameters_le {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) :
    geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) ≤
      (1 + C_gaussianDominationCombinedDistance) *
        (geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m) := by sorry
