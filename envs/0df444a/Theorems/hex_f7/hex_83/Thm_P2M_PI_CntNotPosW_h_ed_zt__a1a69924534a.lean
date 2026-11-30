-- Prove2me | Theorems.hex_f7.hex_83.Thm_P2M_PI_CntNotPosW_h_ed_zt__a1a69924534a
-- name    : P2M_PI_CntNotPosW_h_ed_zt__a1a69924534a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:42:00.625689+00:00
-- url     : https://prove2.me/theorems/f7835031-011c-42eb-8de1-ab0bb6556454
-- title:
--   P2 M PI Cnt Not Pos W h ed zt  a1a69924534a: P2 M PI Cnt Not Pos W h ed zt  a1a69924534a
-- statement:
--   The P2 M PI Cnt Not Pos W h ed zt  a1a69924534a construction uses the P2 M PI Cnt Not Pos W h ed zt  a1a69924534a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean#L130-L131

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))

theorem P2M_PI_CntNotPosW_h_ed_zt__a1a69924534a (b : Fin r) : S.hT (ed F F' b) (zt' F F') = 0 := by sorry

alias «PI».«CntNotPosW».«h_ed_zt'» := P2M_PI_CntNotPosW_h_ed_zt__a1a69924534a
