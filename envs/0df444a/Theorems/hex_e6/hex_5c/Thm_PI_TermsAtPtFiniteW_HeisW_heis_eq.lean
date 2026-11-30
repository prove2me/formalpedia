-- Prove2me | Theorems.hex_e6.hex_5c.Thm_PI_TermsAtPtFiniteW_HeisW_heis_eq
-- name    : PI.TermsAtPtFiniteW.HeisW.heis_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:51:48.775553+00:00
-- url     : https://prove2.me/theorems/e65c7458-08c9-59e0-8cbd-086745ea46c9
-- title:
--   Heis W: heis eq
-- statement:
--   The Heis W construction uses the heis eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/HeisOpHolds.lean#L28-L32

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.HeisW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TermsAtPtFiniteW.HeisW.heis_eq (e a : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E) (v : S.V) :
    PI.TermsAtPtFiniteW.heisFun e a s v = v + nilF e a s v := by sorry
