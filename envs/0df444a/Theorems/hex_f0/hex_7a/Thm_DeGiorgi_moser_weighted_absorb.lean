-- Prove2me | Theorems.hex_f0.hex_7a.Thm_DeGiorgi_moser_weighted_absorb
-- name    : DeGiorgi.moser_weighted_absorb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:34.101374+00:00
-- url     : https://prove2.me/theorems/f07a20bf-8b25-50e3-85ca-ba5a8a92b701
-- title:
--   De Giorgi: moser weighted absorb
-- statement:
--   The De Giorgi construction uses the moser weighted absorb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L891-L952
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L891-L952

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_weighted_absorb
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Quad M η ζ ψ ψd : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * ψd x * Quad x ∂μ ≤
        ∫ x, 2 * η x * |ψ x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * Quad x)
    (hψd_pos : ∀ᵐ x ∂μ, 0 < ψd x)
    (hleft_int : Integrable (fun x => η x ^ 2 * ψd x * Quad x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |ψ x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * (|ψ x| ^ 2 / ψd x)) μ) :
    ∫ x, η x ^ 2 * ψd x * Quad x ∂μ ≤
      4 * Λ * ∫ x, ζ x ^ 2 * (|ψ x| ^ 2 / ψd x) ∂μ := by sorry
