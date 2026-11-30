-- Prove2me | Theorems.hex_e6.hex_e4.Thm_PositivityTheory_Xgn_MultihomogeneousTwistFinite_eval_mul_ne
-- name    : PositivityTheory.Xgn.MultihomogeneousTwistFinite.eval_mul_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:47.691133+00:00
-- url     : https://prove2.me/theorems/e6e4972a-ed6a-5881-b7a8-5195ec0742ba
-- title:
--   Multihomogeneous Twist Finite: eval mul ne
-- statement:
--   The Multihomogeneous Twist Finite construction uses the eval mul ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousTwistFinite.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousTwistFinite.lean#L26-L34

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_52.hex_12.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FiniteNonvanishingSelection
import Definitions.hex_21.hex_56.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousTwistFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousTwistFinite
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem PositivityTheory.Xgn.MultihomogeneousTwistFinite.eval_mul_ne {K : Type} [Fintype K] {ι : K → Type} (c : ∀ k, ι k)
    (d : K → ℕ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) (u : MvPolynomial (Σ k, ι k) ℤ)
    (hu : eval z (MvPolynomial.map (Int.castRingHom ℂ) u) ≠ 0) :
    eval z (MvPolynomial.map (Int.castRingHom ℂ)
      (u * ∏ k, (X ⟨k, c k⟩ : MvPolynomial (Σ k, ι k) ℤ) ^ d k)) ≠ 0 := by sorry
