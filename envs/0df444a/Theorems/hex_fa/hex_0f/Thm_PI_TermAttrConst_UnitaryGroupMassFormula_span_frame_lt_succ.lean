-- Prove2me | Theorems.hex_fa.hex_0f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_span_frame_lt_succ
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.span_frame_lt_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:18.517254+00:00
-- url     : https://prove2.me/theorems/fa0fe741-3075-580f-b822-aa4b2ca66b65
-- title:
--   Unitary Group Mass Formula: span frame lt succ
-- statement:
--   The Unitary Group Mass Formula construction uses the span frame lt succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L155-L165

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.span_frame_lt_succ (F : LFlag S r T) (i : Fin r) :
    Submodule.span E (frame F '' {c | c < i.succ}) ≤ F.fl.Xa (i.1 + 1) := by sorry
