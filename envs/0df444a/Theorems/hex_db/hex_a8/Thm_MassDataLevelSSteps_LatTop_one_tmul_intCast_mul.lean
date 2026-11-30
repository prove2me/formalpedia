-- Prove2me | Theorems.hex_db.hex_a8.Thm_MassDataLevelSSteps_LatTop_one_tmul_intCast_mul
-- name    : MassDataLevelSSteps.LatTop.one_tmul_intCast_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:52:43.708491+00:00
-- url     : https://prove2.me/theorems/dba83da4-0995-52ec-a36a-2423ef0b5ca0
-- title:
--   Lat Top: one tmul int Cast mul
-- statement:
--   The Lat Top construction uses the one tmul int Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatTop.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatTop.lean#L112-L121

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9d.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TypedNeOf
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem MassDataLevelSSteps.LatTop.one_tmul_intCast_mul (N : ℤ) (e : E) :
    (1 : Fv F v) ⊗ₜ[F] ((N : E) * e) = (N : Fv F v) ⊗ₜ[F] e := by sorry
