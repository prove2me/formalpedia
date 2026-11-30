-- Prove2me | Theorems.hex_e9.hex_47.Thm_PI_FRS_fvec_mem_Xa
-- name    : PI.FRS.fvec_mem_Xa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:25:15.456335+00:00
-- url     : https://prove2.me/theorems/e947537c-6311-5d26-a473-ac1f25d7df6a
-- title:
--   FRS: fvec mem Xa
-- statement:
--   The FRS construction uses the fvec mem Xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L68-L72

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.FRS.fvec_mem_Xa (F : FlagG S r T) (m : Fin (r + 1)) (hm : m.val < r) :
    F.fvec m ∈ F.Xa (m.val + 1) := by sorry
