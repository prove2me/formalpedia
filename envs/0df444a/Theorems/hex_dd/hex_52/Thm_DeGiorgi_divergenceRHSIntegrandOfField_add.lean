-- Prove2me | Theorems.hex_dd.hex_52.Thm_DeGiorgi_divergenceRHSIntegrandOfField_add
-- name    : DeGiorgi.divergenceRHSIntegrandOfField_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:43.922164+00:00
-- url     : https://prove2.me/theorems/dd524768-d184-55dd-b191-8ec532b16cbb
-- title:
--   De Giorgi: divergence RHSIntegrand Of Field add
-- statement:
--   The divergence-form RHS integrand is additive in the test slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L438-L448
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L438-L448

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.divergenceRHSIntegrandOfField_add
    {Ω : Set E} {F : E → E} {v₁ v₂ : E → ℝ}
    (hv₁ : MemW1pWitness 2 v₁ Ω)
    (hv₂ : MemW1pWitness 2 v₂ Ω) :
    divergenceRHSIntegrandOfField F (hv₁.add hv₂) =
      fun x => divergenceRHSIntegrandOfField F hv₁ x + divergenceRHSIntegrandOfField F hv₂ x := by sorry
