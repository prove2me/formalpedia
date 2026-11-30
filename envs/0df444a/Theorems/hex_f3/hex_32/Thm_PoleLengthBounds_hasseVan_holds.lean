-- Prove2me | Theorems.hex_f3.hex_32.Thm_PoleLengthBounds_hasseVan_holds
-- name    : PoleLengthBounds.hasseVan_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:30.716442+00:00
-- url     : https://prove2.me/theorems/f3322dd7-000f-5e67-a1e2-1f715ad02895
-- title:
--   Pole Length Bounds: hasse Van holds
-- statement:
--   The Pole Length Bounds construction uses the hasse Van holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseVan.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/HasseVan.lean#L20-L26

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds

theorem PoleLengthBounds.hasseVan_holds : HasseVan := by sorry
