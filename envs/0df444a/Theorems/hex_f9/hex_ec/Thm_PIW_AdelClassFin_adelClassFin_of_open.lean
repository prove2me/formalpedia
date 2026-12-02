-- Prove2me | Theorems.hex_f9.hex_ec.Thm_PIW_AdelClassFin_adelClassFin_of_open
-- name    : PIW.AdelClassFin.adelClassFin_of_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:48:34.900402+00:00
-- url     : https://prove2.me/theorems/f9ec130a-bb7e-4651-9b0f-454d2047bdaa
-- title:
--   Adel Class Fin: adel Class Fin of open
-- statement:
--   The Adel Class Fin construction uses the adel Class Fin of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/Partial.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/Partial.lean#L16-L18

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_IsImgTrans
import Definitions.hex_ea.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_KsetMulVecMem
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_dd.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StHOfOpen
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_Partial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin

theorem PIW.AdelClassFin.adelClassFin_of_open (h1 : SpOne) (h2 : IdealBoundAll) (h3 : SvMajE) (h4 : SvCodiff) (h5 : SvBasis)
    (h6 : SvGramDet) (h7 : SvReal) : PI.AdelClassFin.AdelClassFin := by sorry
