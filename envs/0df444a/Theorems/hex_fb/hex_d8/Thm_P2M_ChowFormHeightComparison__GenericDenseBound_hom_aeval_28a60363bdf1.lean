-- Prove2me | Theorems.hex_fb.hex_d8.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_hom_aeval_28a60363bdf1
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_hom_aeval_28a60363bdf1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:47.851323+00:00
-- url     : https://prove2.me/theorems/fbd8f90e-e662-584a-9379-6c745b20993a
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound hom aeval 28a60363bdf1: P2 M Chow Form Height Comparison  Generic Dense Bound hom aeval 28a60363bdf1
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound hom aeval 28a60363bdf1 construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound hom aeval 28a60363bdf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L81-L86

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound

theorem P2M_ChowFormHeightComparison__GenericDenseBound_hom_aeval_28a60363bdf1 {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : Fin n → A)
    (g : MvPolynomial (Fin n) ℤ) : φ (aeval z g) = aeval (fun i => φ (z i)) g := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«hom_aeval» := P2M_ChowFormHeightComparison__GenericDenseBound_hom_aeval_28a60363bdf1
