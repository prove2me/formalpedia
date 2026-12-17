-- Prove2me | Theorems.hex_f4.hex_a5.Thm_GlobalTheory_T_p_adic_embedding_place_extension
-- name    : GlobalTheory.T.p_adic_embedding_place_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:04:50.060583+00:00
-- url     : https://prove2.me/theorems/f4a5cd31-b40b-5c82-8149-21b71289d952
-- title:
--   T: p adic embedding place extension
-- statement:
--   The T construction uses the p adic embedding place extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension
import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_02.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.p_adic_embedding_place_extension : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ_[p]), ∃ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v), (p : 𝓞 F) ∈ v.asIdeal ∧ ∀ a, ‖ι a‖ ≤ 1 ↔ a ∈ e.O := by sorry
