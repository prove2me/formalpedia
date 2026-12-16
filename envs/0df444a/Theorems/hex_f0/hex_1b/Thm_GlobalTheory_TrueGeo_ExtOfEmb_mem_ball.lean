-- Prove2me | Theorems.hex_f0.hex_1b.Thm_GlobalTheory_TrueGeo_ExtOfEmb_mem_ball
-- name    : GlobalTheory.TrueGeo.ExtOfEmb.mem_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:39:36.414484+00:00
-- url     : https://prove2.me/theorems/f01baa0b-faed-5469-8cb7-5d2126273400
-- title:
--   Ext Of Emb: mem ball
-- statement:
--   The Ext Of Emb construction uses the mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L160-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingPlaceExtension.lean#L160-L160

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
variable {K : Type} [Field K]

theorem GlobalTheory.TrueGeo.ExtOfEmb.mem_ball (ι : K →+* ℂ_[p]) (z : K) : z ∈ ball ι ↔ ‖ι z‖ ≤ 1 := by sorry
