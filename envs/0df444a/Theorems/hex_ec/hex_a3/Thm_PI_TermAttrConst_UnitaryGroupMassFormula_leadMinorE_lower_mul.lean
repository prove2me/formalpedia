-- Prove2me | Theorems.hex_ec.hex_a3.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_leadMinorE_lower_mul
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_lower_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:37.639009+00:00
-- url     : https://prove2.me/theorems/eca35d52-f793-5003-9c8f-3e954163b0f2
-- title:
--   Unitary Group Mass Formula: lead Minor E lower mul
-- statement:
--   The Unitary Group Mass Formula construction uses the lead Minor E lower mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L94-L101

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_lower_mul {N : ℕ} (A Z : Matrix (Fin N) (Fin N) E) (hA : IsLoUni A) (l : ℕ) :
    leadMinorE (A * Z) l = leadMinorE Z l := by sorry
