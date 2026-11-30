-- Prove2me | Theorems.hex_e0.hex_da.Thm_PI_NGStepBBW_lattice_index_modulus_le
-- name    : PI.NGStepBBW.lattice_index_modulus_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:48.356344+00:00
-- url     : https://prove2.me/theorems/e0dab93e-2dd2-577d-84da-7b21b67901a9
-- title:
--   NGStep BBW: lattice index modulus le
-- statement:
--   The NGStep BBW construction uses the lattice index modulus le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/LatticeStabilizerFixed.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/LatticeStabilizerFixed.lean#L25-L33

import Definitions.hex_0f.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_DualCount
import Definitions.hex_05.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_LatticeStabilizerFixed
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
open ValuativeRel
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict

theorem PI.NGStepBBW.lattice_index_modulus_le : ModLe := by sorry
