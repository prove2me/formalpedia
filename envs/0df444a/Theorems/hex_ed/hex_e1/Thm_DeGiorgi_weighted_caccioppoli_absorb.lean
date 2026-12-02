-- Prove2me | Theorems.hex_ed.hex_e1.Thm_DeGiorgi_weighted_caccioppoli_absorb
-- name    : DeGiorgi.weighted_caccioppoli_absorb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:39.766966+00:00
-- url     : https://prove2.me/theorems/ede1e0a1-1b94-5ee6-aeb5-293e55c33527
-- title:
--   De Giorgi: weighted caccioppoli absorb
-- statement:
--   Abstract absorption step for weighted Caccioppoli.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L972-L1015
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L972-L1015

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.weighted_caccioppoli_absorb
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E M η ζ v : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * E x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * E x)
    (hleft_int : Integrable (fun x => η x ^ 2 * E x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |v x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * |v x| ^ 2) μ) :
    ∫ x, η x ^ 2 * E x ∂μ ≤ 4 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by sorry
