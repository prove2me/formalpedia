-- Prove2me | Theorems.hex_e2.hex_0b.Thm_DeGiorgi_supersolutionInvMajorant_rpow_half
-- name    : DeGiorgi.supersolutionInvMajorant_rpow_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:41.770212+00:00
-- url     : https://prove2.me/theorems/e20b7e45-6bb0-5874-80f5-3283a04f8e52
-- title:
--   De Giorgi: supersolution Inv Majorant rpow half
-- statement:
--   The De Giorgi construction uses the supersolution Inv Majorant rpow half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L443-L477
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L443-L477

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolutionInvMajorant_rpow_half
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ((((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
          (1 / p₀)) *
        superIterNormInv (d := d) (u := u) p₀ 0) ^ (p₀ / 2))
      =
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^ (1 / 2 : ℝ) := by sorry
