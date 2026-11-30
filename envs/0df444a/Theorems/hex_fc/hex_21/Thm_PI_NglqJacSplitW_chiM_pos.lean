-- Prove2me | Theorems.hex_fc.hex_21.Thm_PI_NglqJacSplitW_chiM_pos
-- name    : PI.NglqJacSplitW.chiM_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:34:43.359543+00:00
-- url     : https://prove2.me/theorems/fc210b2e-10ff-46e6-9ce4-4c41566c592a
-- title:
--   Nglq Jac Split W: chi M pos
-- statement:
--   The Nglq Jac Split W construction uses the chi M pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JacobianTransvectionSplitting/GoodTransvection.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JacobianTransvectionSplitting/GoodTransvection.lean#L72-L75

import Mathlib
import Definitions.hex_82.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_FactorOneOfDiscrete
import Definitions.hex_f6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_GoodTransvection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open PI PI.NglqJacSplitW
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [LocallyCompactSpace F] [SecondCountableTopology F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PI.NglqJacSplitW.chiM_pos (M : Matrix ι ι F) (hM : IsUnit M.det) : 0 < chiM M hM := by sorry
