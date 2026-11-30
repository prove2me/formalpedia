-- Prove2me | Theorems.hex_e5.hex_de.Thm_PI_OddDualWeyl_Uniq_det_P_ne
-- name    : PI.OddDualWeyl.Uniq.det_P_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:14:19.492789+00:00
-- url     : https://prove2.me/theorems/e5de9f59-3c54-4934-8bdb-28447c674c14
-- title:
--   Uniq: det P ne
-- statement:
--   The Uniq construction uses the det P ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/HighestWeightVectorUnique.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/HighestWeightVectorUnique.lean#L54-L55

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_83.hex_bc.Def_Lemmata_GeneralBFactRightAlt_Imports
import Definitions.hex_57.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightVectorUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl PI.OddDualWeyl.Uniq
variable {Rg : Type*} [CommRing Rg] {k : ℕ}

theorem PI.OddDualWeyl.Uniq.det_P_ne : (P Rg k).det * (P Rg k).det = 1 := by sorry
