-- Prove2me | Theorems.hex_e2.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_st_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.st_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:24:11.065155+00:00
-- url     : https://prove2.me/theorems/e2b085a4-6ff8-5fe6-ab13-1fbfff523b61
-- title:
--   Evaluation Equivalence: st single
-- statement:
--   The Evaluation Equivalence construction uses the st single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L63-L73

import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Definitions.hex_bd.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_LFSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.st_single (a b : Fin (2 * r + k + 1)) :
    Hpk k r * (Matrix.single a b (1 : ℂ))ᴴ * Hpk k r =
      Matrix.single (flipB k r b) (flipB k r a) (sgnB k r b * sgnB k r a) := by sorry
