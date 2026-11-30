-- Prove2me | Theorems.hex_fd.hex_d4.Thm_PI_TermsAtPtFiniteW_CellW_lo_mul
-- name    : PI.TermsAtPtFiniteW.CellW.lo_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:27:33.454086+00:00
-- url     : https://prove2.me/theorems/fdd4513b-19cb-5762-9806-bcb521536d30
-- title:
--   Cell W: lo mul
-- statement:
--   The Cell W construction uses the lo mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBase.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/CellBase.lean#L112-L117

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} [Field K] {k : ℕ}

theorem PI.TermsAtPtFiniteW.CellW.lo_mul {A B : Matrix (Fin k) (Fin k) K} (hA : IsLoUni A) (hB : IsLoUni B) : IsLoUni (A * B) := by sorry
