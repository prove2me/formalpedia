-- Prove2me | Theorems.hex_de.hex_7d.Thm_WlocSk_Port_conjP_measurableEmbedding
-- name    : WlocSk.Port.conjP_measurableEmbedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:23.810452+00:00
-- url     : https://prove2.me/theorems/de7dee17-9bf2-4a0f-bb0c-cc53c085c95c
-- title:
--   Port: conj P measurable Embedding
-- statement:
--   The Port construction uses the conj P measurable Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SchurOrthogonalityRelations.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SchurOrthogonalityRelations.lean#L42-L43

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_d9.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SchurOrthogonalityRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WlocSk WlocSk.Port
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open PI.UpqRep
variable {n : ℕ} (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ)

theorem WlocSk.Port.conjP_measurableEmbedding (hP : IsUnit P) : MeasurableEmbedding (conjPrime₂ ε P) := by sorry
