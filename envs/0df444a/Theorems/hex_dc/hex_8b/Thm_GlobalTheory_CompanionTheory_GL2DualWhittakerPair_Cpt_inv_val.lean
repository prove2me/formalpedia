-- Prove2me | Theorems.hex_dc.hex_8b.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_inv_val
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.inv_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:21.534196+00:00
-- url     : https://prove2.me/theorems/dc8b287e-9213-53a7-82d0-84ee3ef51fd3
-- title:
--   Cpt: inv val
-- statement:
--   The Cpt construction uses the inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportCompactBoundedEntries.lean#L68-L77

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.inv_val (x : F) (a b : Fˣ) (κ : GL (Fin 2) F) :
    ((uni2 x * dg2 a b * κ)⁻¹ : GL (Fin 2) F).val =
      (κ⁻¹ : GL (Fin 2) F).val * !![((a⁻¹ : Fˣ) : F), -(x * ((a⁻¹ : Fˣ) : F)); 0, ((b⁻¹ : Fˣ) : F)] := by sorry
