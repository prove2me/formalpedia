-- Prove2me | Theorems.hex_f1.hex_a3.Thm_PI_SSAscent_UnitaryGroupMassFormula_restrict_liftSub
-- name    : PI.SSAscent.UnitaryGroupMassFormula.restrict_liftSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:07.229912+00:00
-- url     : https://prove2.me/theorems/f1a37bcd-8089-5c40-ae9c-76f080c51990
-- title:
--   Unitary Group Mass Formula: restrict lift Sub
-- statement:
--   The Unitary Group Mass Formula construction uses the restrict lift Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/IsSemisimpleOfIsSSRep.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/IsSemisimpleOfIsSSRep.lean#L58-L61

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}

theorem PI.SSAscent.UnitaryGroupMassFormula.restrict_liftSub (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) (W : Submodule k (Fin a → k))
    (h : A ≤ stabAlg W) : (liftSub A W h).restrictScalars k = W := by sorry
