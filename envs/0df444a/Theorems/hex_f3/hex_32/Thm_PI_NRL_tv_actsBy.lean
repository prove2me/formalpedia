-- Prove2me | Theorems.hex_f3.hex_32.Thm_PI_NRL_tv_actsBy
-- name    : PI.NRL.tv_actsBy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:45:21.438156+00:00
-- url     : https://prove2.me/theorems/f332f0b4-fa82-571c-b5a2-c5cd5b86ed6a
-- title:
--   NRL: tv acts By
-- statement:
--   The NRL construction uses the tv acts By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L200-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L200-L213

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}

theorem PI.NRL.tv_actsBy (F : LFlag S r T) (a : Fin r) (v : S.V) (l : E) (hee hev hve)
    (w : Fin (r + 1) → 𝓞 E) (hw : ∀ c, S.hT v (frame F c) = (w c : E)) :
    ActsBy (tvEquiv (F.fl.e a) v l hee hev hve) (frame F) (1 + rowMat (Fin.castSucc a) w) := by sorry
