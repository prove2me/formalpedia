-- Prove2me | Theorems.hex_e2.hex_66.Thm_GlobalTheory_exists_embedding_padicAlgCl_place
-- name    : GlobalTheory.exists_embedding_padicAlgCl_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:07:57.580377+00:00
-- url     : https://prove2.me/theorems/e26685ab-a5f3-4737-8ed2-c5bf71d37308
-- title:
--   Global Theory: exists embedding padic Alg Cl place
-- statement:
--   The Global Theory construction uses the exists embedding padic Alg Cl place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingPadicAlgClPlace.lean#L41-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsEmbeddingPadicAlgClPlace.lean#L41-L92

import Mathlib
import Definitions.hex_b7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSumLt
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_embedding_padicAlgCl_place (E : Type) [Field E] [NumberField E] (l : ℕ)
    [Fact l.Prime] : ∃ (τ : E →+* PadicAlgCl l) (w : HeightOneSpectrum (𝓞 E)),
      ∀ x : 𝓞 E, ‖τ (x : E)‖ < 1 ↔ x ∈ w.asIdeal := by sorry
