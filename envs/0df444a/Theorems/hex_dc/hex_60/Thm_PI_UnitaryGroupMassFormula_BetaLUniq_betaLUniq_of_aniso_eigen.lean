-- Prove2me | Theorems.hex_dc.hex_60.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of_aniso_eigen
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of_aniso_eigen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:39:54.890197+00:00
-- url     : https://prove2.me/theorems/dc60013d-c90e-492a-bbd4-42f9961344c1
-- title:
--   Beta LUniq: beta LUniq of aniso eigen
-- statement:
--   The Beta LUniq construction uses the beta LUniq of aniso eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/BetaLUniqOfAnisoEigen.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/BetaLUniqOfAnisoEigen.lean#L13-L14

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c4.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_AgreeOnH
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_1a.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_BetaLUniqOfAnisoEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq

theorem PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of_aniso_eigen (h3 : WAniso) (h5 : EigenvalueLastLineOne) : PI.BetaLUniq := by sorry
