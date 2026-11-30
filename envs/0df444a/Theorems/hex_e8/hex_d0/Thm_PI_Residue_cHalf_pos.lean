-- Prove2me | Theorems.hex_e8.hex_d0.Thm_PI_Residue_cHalf_pos
-- name    : PI.Residue.cHalf_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:40:04.86858+00:00
-- url     : https://prove2.me/theorems/e8d0a257-8ca9-421a-9e2d-4c25f11f3eac
-- title:
--   Residue: c Half pos
-- statement:
--   The Residue construction uses the c Half pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ResidueLatticeCount/MemSmulNormLeOne.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ResidueLatticeCount/MemSmulNormLeOne.lean#L16-L16

import Mathlib
import Definitions.hex_03.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnitPreserving
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_MemSmulNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace NumberField.Units MeasureTheory
open scoped ENNReal Classical Pointwise
noncomputable section
open PI PI.Residue
variable (K : Type) [Field K] [NumberField K]

theorem PI.Residue.cHalf_pos : 0 < cHalf K := by sorry
