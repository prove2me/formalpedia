-- Prove2me | Theorems.hex_fd.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_haar_of_equiv
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.haar_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:31:49.562183+00:00
-- url     : https://prove2.me/theorems/fdda1480-8c5d-58c0-9d7b-514518b55e01
-- title:
--   Base: haar of equiv
-- statement:
--   The Base construction uses the haar of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnipotentExpHaarSqrtBound.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnipotentExpHaarSqrtBound.lean#L15-L29

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S MeasureTheory
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F : ℕ → Submodule ℝ A} {L : ℕ} {st : A →ₗ[ℝ] A}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.haar_of_equiv [MeasurableSpace A] [BorelSpace A] [MeasurableSpace E] [BorelSpace E]
    (hF : IsFil F L) (hst : IsAdj F st) (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃ₗ[ℝ] lieN F st) :
    SigmaFinite (μ.map fun x => NormedSpace.exp (e x : A)) ∧
      (μ.map fun x => NormedSpace.exp (e x : A)) ≠ 0 ∧
      (μ.map fun x => NormedSpace.exp (e x : A)) {x | x ∉ grpN F st} = 0 ∧
      ∀ s ∈ grpN F st, (μ.map fun x => NormedSpace.exp (e x : A)).map (s * ·) =
        μ.map fun x => NormedSpace.exp (e x : A) := by sorry
