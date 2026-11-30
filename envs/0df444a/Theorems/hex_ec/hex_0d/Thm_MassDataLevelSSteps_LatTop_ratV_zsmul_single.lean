-- Prove2me | Theorems.hex_ec.hex_0d.Thm_MassDataLevelSSteps_LatTop_ratV_zsmul_single
-- name    : MassDataLevelSSteps.LatTop.ratV_zsmul_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:01:44.082148+00:00
-- url     : https://prove2.me/theorems/ec0d649c-0a73-4efb-b656-b4f152426397
-- title:
--   Lat Top: rat V zsmul single
-- statement:
--   The Lat Top construction uses the rat V zsmul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatTop.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatTop.lean#L123-L132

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

theorem MassDataLevelSSteps.LatTop.ratV_zsmul_single (N : ℤ) (j : Fin n) (e : E) :
    ratV (F := F) (Fv F v) (N • (Pi.single j e : Fin n → E)) =
      (N : Fv F v) • (Pi.single j ((1 : Fv F v) ⊗ₜ[F] e) : Fin n → Fv F v ⊗[F] E) := by sorry
