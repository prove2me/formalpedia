-- Prove2me | Theorems.hex_e4.hex_e6.Thm_GlobalTheory_JSW_SpanModel_mspan_le_leftInv
-- name    : GlobalTheory.JSW.SpanModel.mspan_le_leftInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:15.217679+00:00
-- url     : https://prove2.me/theorems/e4e64999-ec28-50a1-914e-cc9a06904ce0
-- title:
--   Span Model: mspan le left Inv
-- statement:
--   The Span Model construction uses the mspan le left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SmoothSpanLeMspan.lean#L56-L70

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SpanModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.SpanModel.mspan_le_leftInv (π : CuspSub E a) : mspan π ≤ leftInv E a := by sorry
