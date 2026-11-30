-- Prove2me | Theorems.hex_e8.hex_34.Thm_GlobalTheory_StandardLatticeSpan_map_mem_span_int
-- name    : GlobalTheory.StandardLatticeSpan.map_mem_span_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:42.496805+00:00
-- url     : https://prove2.me/theorems/e8341b5b-e2ec-5200-9062-da615c7f3db7
-- title:
--   Standard Lattice Span: map mem span int
-- statement:
--   The Standard Lattice Span construction uses the map mem span int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMemSpanField.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMemSpanField.lean#L43-L60

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.StandardLatticeSpan
open NumberField
variable {E E' : Type} [Field E] [Field E'] (f : E ≃+* E') {n : ℕ}

theorem GlobalTheory.StandardLatticeSpan.map_mem_span_int (s : Set (Fin n → E)) {x : Fin n → E}
    (hx : x ∈ Submodule.span (𝓞 E) s) :
    (fun i ↦ f (x i)) ∈
      Submodule.span (𝓞 E') ((fun (x : Fin n → E) (i : Fin n) ↦ f (x i)) '' s) := by sorry
