-- Prove2me | Theorems.hex_f6.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_finalA_wt_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.finalA_wt_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:58.498589+00:00
-- url     : https://prove2.me/theorems/f6210af9-af11-59cb-a48d-80449fc99fab
-- title:
--   DS: final A wt mem
-- statement:
--   The DS construction uses the final A wt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FinalA.lean#L62-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FinalA.lean#L62-L107

import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.finalA_wt_mem (hE : IsGlRep E) (hU : IsKUnitary ε E) (S : Submodule ℂ M) [FiniteDimensional ℂ S]
    (hS : ∀ c, ∀ v ∈ S, E c c v ∈ S) (f : S →ₗ[ℂ] M)
    (hf : ∀ (ν : Fin n → ℝ) (s : S), (∀ c, E c c (s : M) = (ν c : ℂ) • (s : M)) →
      ∀ c, E c c (f s) = (ν c : ℂ) • f s)
    {y : M} (hy : y ∈ LinearMap.range f) (hy0 : y ≠ 0) {μ : Fin n → ℝ}
    (hμ : ∀ c, E c c y = (μ c : ℂ) • y) :
    ∃ s ∈ S, s ≠ 0 ∧ ∀ c, E c c s = (μ c : ℂ) • s := by sorry
