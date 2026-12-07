-- Prove2me | Theorems.hex_f3.hex_99.Thm_GlobalTheory_CompanionTheory_LFCoords_val_uni_dg_mul_last
-- name    : GlobalTheory.CompanionTheory.LFCoords.val_uni_dg_mul_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:36.303512+00:00
-- url     : https://prove2.me/theorems/f3990223-979c-54ce-9cb6-d9f19504af62
-- title:
--   LFCoords: val uni dg mul last
-- statement:
--   The LFCoords construction uses the val uni dg mul last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L98-L106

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

theorem GlobalTheory.CompanionTheory.LFCoords.val_uni_dg_mul_last (x : F) (a b : Fˣ) (κ : GL (Fin 2) F) (j : Fin 2) :
    ((uni2 x * dg2 a b * κ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 j =
      (b : F) * (κ : Matrix (Fin 2) (Fin 2) F) 1 j := by sorry
