-- Prove2me | Theorems.hex_f8.hex_1d.Thm_DeGiorgi_supersolution_ae_closeout_inv
-- name    : DeGiorgi.supersolution_ae_closeout_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:20:00.202945+00:00
-- url     : https://prove2.me/theorems/f81d135e-9c2f-51a3-94fe-d379b0990e79
-- title:
--   De Giorgi: supersolution ae closeout inv
-- statement:
--   Closeout: pass from iterated `L^{pₙ}(B_{rₙ})` bounds to an a.e. `L^∞`
--   bound on `u⁻¹` over `B_{1/2}`.
--
--   Since `rₙ > 1/2` for all `n` and `pₙ → ∞`, the `L^{pₙ}` norms converge to
--   the `L^∞` norm. The uniform bound from the iteration + geometric majorant
--   gives the pointwise bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L701-L813
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L701-L813

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_ae_closeout_inv
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      |(u x)⁻¹| ^ p₀ ≤
        C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
          ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume := by sorry
