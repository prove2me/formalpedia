-- Prove2me | Theorems.hex_ea.hex_1a.Thm_GlobalTheory_TrueGeo_ExtOfEmb_normAbv_apply
-- name    : GlobalTheory.TrueGeo.ExtOfEmb.normAbv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:30:38.849357+00:00
-- url     : https://prove2.me/theorems/ea1aaae1-dd91-5fe9-abbe-cb57d9b13b92
-- title:
--   Ext Of Emb: norm Abv apply
-- statement:
--   The Ext Of Emb construction uses the norm Abv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L79-L79

import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ExtOfEmb
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.ExtOfEmb.normAbv_apply (φ : F →+* ℂ_[p]) (x : F) : normAbv φ x = ‖φ x‖ := by sorry
