-- Prove2me | Theorems.hex_e1.hex_6c.Thm_DeGiorgi_superPowerCutoff_memW1p_energy_of_supersolution_core
-- name    : DeGiorgi.superPowerCutoff_memW1p_energy_of_supersolution_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:14:08.646164+00:00
-- url     : https://prove2.me/theorems/e16cd982-bbc0-5b74-b08c-e1bfb9bd6d22
-- title:
--   De Giorgi: super Power Cutoff mem W1p energy of supersolution core
-- statement:
--   The De Giorgi construction uses the super Power Cutoff mem W1p energy of supersolution core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseEnergy.lean#L640-L1477
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseEnergy.lean#L640-L1477

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_e2.hex_9b.Def_DeGiorgi_Supersolutions_Caccioppoli
import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem DeGiorgi.superPowerCutoff_memW1p_energy_of_supersolution_core
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoff (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume := by sorry
