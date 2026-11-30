-- Prove2me | Theorems.hex_eb.hex_98.Thm_GlobalTheory_ResidueSpanLift_span_eq_top_of_span_residue_eq_top
-- name    : GlobalTheory.ResidueSpanLift.span_eq_top_of_span_residue_eq_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:51:32.731672+00:00
-- url     : https://prove2.me/theorems/eb985ec6-721f-4de3-b1c1-ecbee2ce00ee
-- title:
--   Residue Span Lift: span eq top of span residue eq top
-- statement:
--   The Residue Span Lift construction uses the span eq top of span residue eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L38-L53

import Mathlib
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResidueSpanLift
open IsLocalRing

theorem GlobalTheory.ResidueSpanLift.span_eq_top_of_span_residue_eq_top {O ι : Type} [CommRing O] [IsLocalRing O] {a : ℕ}
    (M : ι → Matrix (Fin a) (Fin a) O)
    (h : Submodule.span (ResidueField O)
      (Set.range fun g : ι => (M g).map (residue O)) = ⊤) :
    Submodule.span O (Set.range M) = ⊤ := by sorry
