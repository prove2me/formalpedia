-- Prove2me | Theorems.hex_e8.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_measurableEmbedding_leftMul_of_isUnit
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.measurableEmbedding_leftMul_of_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:20.963695+00:00
-- url     : https://prove2.me/theorems/e8e8ac2d-08e5-5a81-89b8-e49c774f7d15
-- title:
--   Schur Orthogonality Lemmas: measurable Embedding left Mul of is Unit
-- statement:
--   The Schur Orthogonality Lemmas construction uses the measurable Embedding left Mul of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MeasurableEmbeddingLeftMulOfIsUnit.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MeasurableEmbeddingLeftMulOfIsUnit.lean#L12-L30

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_b1.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_MeasurableEmbeddingLeftMulOfIsUnit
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
variable {k r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.measurableEmbedding_leftMul_of_isUnit {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : IsUnit g) :
    MeasurableEmbedding (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) g) := by sorry
