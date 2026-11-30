-- Prove2me | Theorems.hex_ff.hex_c9.Thm_GlobalTheory_EmbeddingRangeSpanTop_span_range_embedding_eq_top
-- name    : GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:11.866326+00:00
-- url     : https://prove2.me/theorems/ffc9c5a2-0603-5208-bc5f-552cfef1eb7a
-- title:
--   Embedding Range Span Top: span range embedding eq top
-- statement:
--   The Embedding Range Span Top construction uses the span range embedding eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeEmbeddingEqTop.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeEmbeddingEqTop.lean#L7-L27

import Mathlib
import Definitions.hex_98.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeEmbeddingEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EmbeddingRangeSpanTop
open NumberField

theorem GlobalTheory.EmbeddingRangeSpanTop.span_range_embedding_eq_top (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] :
    Submodule.span ℝ (Set.range fun (a : F) (v : NumberField.InfinitePlace F) ↦
      (NumberField.InfinitePlace.embedding v : F → ℂ) a) = ⊤ := by sorry
