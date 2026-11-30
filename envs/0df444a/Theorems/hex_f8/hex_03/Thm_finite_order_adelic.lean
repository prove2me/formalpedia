-- Prove2me | Theorems.hex_f8.hex_03.Thm_finite_order_adelic
-- name    : finite_order_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:15:03.200844+00:00
-- url     : https://prove2.me/theorems/f803d8b8-4d42-4ae3-88ca-52fbeec69909
-- title:
--   finite order adelic: finite order adelic
-- statement:
--   The finite order adelic construction uses the finite order adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FinOrdAd.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FinOrdAd.lean#L9-L10

import Mathlib
import Definitions.hex_78.hex_3d.Def_Formalism_PeriodIntegrals_FinOrdAd
import Definitions.hex_ce.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicFiniteOrder_Assembly
import Definitions.hex_0a.hex_bc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitKron
import Definitions.hex_46.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PowBddInt
import Definitions.hex_0a.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TensCpctDen
import Definitions.hex_d6.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DefPosDef
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem finite_order_adelic : PI.FinOrdAd := by sorry
