-- Prove2me | Theorems.hex_ed.hex_96.Thm_PositivityTheory_Xgn_MultihomogeneousLine_sum_scale
-- name    : PositivityTheory.Xgn.MultihomogeneousLine.sum_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:57:47.948673+00:00
-- url     : https://prove2.me/theorems/ed96df5d-d7ea-5cc7-a2dc-60711816dc25
-- title:
--   Multihomogeneous Line: sum scale
-- statement:
--   The Multihomogeneous Line construction uses the sum scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MultihomogeneousLineBundle.lean#L13-L21

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_46.hex_83.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialEvalComplexConjugate
import Definitions.hex_a8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousEvalScale
import Definitions.hex_c8.hex_0c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialNormSquareSmooth
import Definitions.hex_b1.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousLine

theorem PositivityTheory.Xgn.MultihomogeneousLine.sum_scale {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : ℕ}
    (u : Fin n → MvPolynomial (Σ k, ι k) ℤ) (a : K → ℕ)
    (hu : ∀ j, GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (u j) a) (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    ∑ j, ‖eval (fun p => c p.1 * z p) (MvPolynomial.map (Int.castRingHom ℂ) (u j))‖ ^ 2 =
      (∏ k, ‖c k‖ ^ a k) ^ 2 * ∑ j, ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) (u j))‖ ^ 2 := by sorry
