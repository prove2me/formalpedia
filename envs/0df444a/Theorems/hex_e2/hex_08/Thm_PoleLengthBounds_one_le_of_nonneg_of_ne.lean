-- Prove2me | Theorems.hex_e2.hex_08.Thm_PoleLengthBounds_one_le_of_nonneg_of_ne
-- name    : PoleLengthBounds.one_le_of_nonneg_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:10.216609+00:00
-- url     : https://prove2.me/theorems/e20847e8-7b9e-5389-ae81-e2eab63ac094
-- title:
--   Pole Length Bounds: one le of nonneg of ne
-- statement:
--   The Pole Length Bounds construction uses the one le of nonneg of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Column.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/Column.lean#L13-L19

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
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

theorem PoleLengthBounds.one_le_of_nonneg_of_ne {a : WithTop ℤ} (h0 : 0 ≤ a) (h1 : a ≠ 0) : 1 ≤ a := by sorry
