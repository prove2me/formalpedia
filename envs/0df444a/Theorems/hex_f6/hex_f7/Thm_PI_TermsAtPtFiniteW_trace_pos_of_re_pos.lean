-- Prove2me | Theorems.hex_f6.hex_f7.Thm_PI_TermsAtPtFiniteW_trace_pos_of_re_pos
-- name    : PI.TermsAtPtFiniteW.trace_pos_of_re_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:52:05.962431+00:00
-- url     : https://prove2.me/theorems/f6f75514-96cc-5d78-9ea0-bbc75d9b9360
-- title:
--   Terms At Pt Finite W: trace pos of re pos
-- statement:
--   The Terms At Pt Finite W construction uses the trace pos of re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L47-L64

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_f7.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_DShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions

theorem PI.TermsAtPtFiniteW.trace_pos_of_re_pos {E : Type} [Field E] [NumberField E] (z : E)
    (h : ∀ τ : E →+* ℂ, 0 < (τ z).re) : 0 < Algebra.trace ℚ E z := by sorry
