-- Prove2me | Theorems.hex_fe.hex_3f.Thm_GlobalTheory_SgSpan_form_zero_right
-- name    : GlobalTheory.SgSpan.form_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:24.899287+00:00
-- url     : https://prove2.me/theorems/fe3fb5e1-381f-5699-b4c2-922e14518ea9
-- title:
--   Sg Span: form zero right
-- statement:
--   The Sg Span construction uses the form zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L21-L23

import Mathlib
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FullySplitStabilizers
import Definitions.hex_d8.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianMassFormula
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.SgSpan

theorem GlobalTheory.SgSpan.form_zero_right {E : Type} [CommRing E] (σ : E →+* E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (x : Fin n → E) : form σ J x 0 = 0 := by sorry
