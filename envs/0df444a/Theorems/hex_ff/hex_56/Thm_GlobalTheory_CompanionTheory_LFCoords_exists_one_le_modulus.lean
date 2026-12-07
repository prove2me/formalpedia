-- Prove2me | Theorems.hex_ff.hex_56.Thm_GlobalTheory_CompanionTheory_LFCoords_exists_one_le_modulus
-- name    : GlobalTheory.CompanionTheory.LFCoords.exists_one_le_modulus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:40.873947+00:00
-- url     : https://prove2.me/theorems/ff560d79-2ab7-5598-a24c-9209e10b4793
-- title:
--   LFCoords: exists one le modulus
-- statement:
--   The LFCoords construction uses the exists one le modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L56-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L56-L77

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCoords
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFCoords.exists_one_le_modulus {κ : GL (Fin 2) F} (hκ : κ ∈ GLnLocal.integralGL F 2) :
    ∃ j, 1 ≤ (modulus ((κ : Matrix (Fin 2) (Fin 2) F) 1 j) : ℝ) := by sorry
