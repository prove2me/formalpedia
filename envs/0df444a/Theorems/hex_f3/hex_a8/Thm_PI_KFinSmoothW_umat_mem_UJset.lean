-- Prove2me | Theorems.hex_f3.hex_a8.Thm_PI_KFinSmoothW_umat_mem_UJset
-- name    : PI.KFinSmoothW.umat_mem_UJset
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:32:16.912867+00:00
-- url     : https://prove2.me/theorems/f3a8c84f-0da7-46cd-898e-a285bc8054fd
-- title:
--   KFin Smooth W: umat mem UJset
-- statement:
--   The KFin Smooth W construction uses the umat mem UJset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/KFiniteSmoothVectors/DenseWeakVectors.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/KFiniteSmoothVectors/DenseWeakVectors.lean#L18-L18

import Definitions.hex_44.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_UnitaryModelOfMultiplicityGardingDensity
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ContDiff
noncomputable section
open PI PI.KFinSmoothW
open PI.UpqRep
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem PI.KFinSmoothW.umat_mem_UJset (h : UJ ε) : umat h ∈ UJset ε := by sorry
