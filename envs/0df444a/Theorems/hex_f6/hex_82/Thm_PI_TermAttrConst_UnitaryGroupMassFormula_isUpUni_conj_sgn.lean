-- Prove2me | Theorems.hex_f6.hex_82.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isUpUni_conj_sgn
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.isUpUni_conj_sgn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:32.13676+00:00
-- url     : https://prove2.me/theorems/f682881a-e01c-5fd9-bb94-62bb6d54fa9a
-- title:
--   Unitary Group Mass Formula: is Up Uni conj sgn
-- statement:
--   The Unitary Group Mass Formula construction uses the is Up Uni conj sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L255-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L255-L264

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
variable {T T' : E}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.isUpUni_conj_sgn {K : Type*} [CommRing K] {B : Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (hB : IsUpUni B) :
    IsUpUni (Matrix.diagonal (fun b : Fin (r + 1) => ((-1 : K) ^ (r - b.val))) * B *
      Matrix.diagonal (fun b : Fin (r + 1) => ((-1 : K) ^ (r - b.val)))) := by sorry
