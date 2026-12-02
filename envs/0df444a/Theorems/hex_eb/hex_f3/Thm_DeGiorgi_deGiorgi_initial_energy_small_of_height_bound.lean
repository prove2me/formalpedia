-- Prove2me | Theorems.hex_eb.hex_f3.Thm_DeGiorgi_deGiorgi_initial_energy_small_of_height_bound
-- name    : DeGiorgi.deGiorgi_initial_energy_small_of_height_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:58.528939+00:00
-- url     : https://prove2.me/theorems/ebf318d8-9cb3-5ab9-b3ed-47b4020fe8e1
-- title:
--   De Giorgi: de Giorgi initial energy small of height bound
-- statement:
--   The De Giorgi construction uses the de Giorgi initial energy small of height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L883-L993
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L883-L993

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_initial_energy_small_of_height_bound
    {K lamStar I₀ : ℝ}
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hI₀_nonneg : 0 ≤ I₀)
    (hheight :
      C_DeGiorgiSmallness d K * Real.sqrt I₀ ≤ lamStar) :
    I₀ ≤
      (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
        (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by sorry
