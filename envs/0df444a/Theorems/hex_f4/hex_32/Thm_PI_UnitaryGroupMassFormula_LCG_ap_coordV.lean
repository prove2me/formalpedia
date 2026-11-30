-- Prove2me | Theorems.hex_f4.hex_32.Thm_PI_UnitaryGroupMassFormula_LCG_ap_coordV
-- name    : PI.UnitaryGroupMassFormula.LCG.ap_coordV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T13:51:27.001838+00:00
-- url     : https://prove2.me/theorems/f4321ed6-5b58-4a7f-88a4-11cbbe984be3
-- title:
--   LCG: ap coord V
-- statement:
--   The LCG construction uses the ap coord V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/ArchPlace.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/ArchPlace.lean#L91-L92

import Mathlib
import Definitions.hex_02.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_SepDefs
import Definitions.hex_b4.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeSizeContinuity_GramLowOf
import Definitions.hex_78.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_ArchPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG
variable (I : Formalism.MainNotions.S.AutInst)

theorem PI.UnitaryGroupMassFormula.LCG.ap_coordV (z : I.GA) (v : InfinitePlace I.F) (w : Fin I.n → I.E) :
    PI.LatCountG.coordV I z v w = qM I z v *ᵥ phv I v w := by sorry
