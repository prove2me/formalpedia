-- Prove2me | Theorems.hex_e9.hex_5f.Thm_GlobalTheory_SpanInfDenominators_le_spanE_inf_toO
-- name    : GlobalTheory.SpanInfDenominators.le_spanE_inf_toO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:57:45.785231+00:00
-- url     : https://prove2.me/theorems/e95f14f3-eef0-5612-99d5-0e31d586b3b1
-- title:
--   Span Inf Denominators: le span E inf to O
-- statement:
--   The Span Inf Denominators construction uses the le span E inf to O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeSpanEInfToO.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeSpanEInfToO.lean#L35-L52

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_2c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeSpanEInfToO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.SpanInfDenominators

theorem GlobalTheory.SpanInfDenominators.le_spanE_inf_toO {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
    (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (U : Submodule E S.V) :
    U ≤ Formalism.MainNotions.S.Lat.spanE S (Λ ⊓ Formalism.MainNotions.S.Lat.toO S U) := by sorry
