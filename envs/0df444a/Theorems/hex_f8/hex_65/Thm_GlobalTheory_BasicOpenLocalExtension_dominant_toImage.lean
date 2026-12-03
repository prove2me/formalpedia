-- Prove2me | Theorems.hex_f8.hex_65.Thm_GlobalTheory_BasicOpenLocalExtension_dominant_toImage
-- name    : GlobalTheory.BasicOpenLocalExtension.dominant_toImage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:32:52.94751+00:00
-- url     : https://prove2.me/theorems/f865275f-576e-5e8e-8163-9fe38b1ac8f7
-- title:
--   Basic Open Local Extension: dominant to Image
-- statement:
--   The Basic Open Local Extension construction uses the dominant to Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L166-L172

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension

theorem GlobalTheory.BasicOpenLocalExtension.dominant_toImage {T P : Scheme.{0}} (φ : T ⟶ P) [QuasiCompact φ] :
    IsSchemeTheoreticallyDominant φ.toImage := by sorry
