-- Prove2me | Theorems.hex_ee.hex_17.Thm_DeGiorgi_divergenceRHSOfField_add
-- name    : DeGiorgi.divergenceRHSOfField_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:50:50.534166+00:00
-- url     : https://prove2.me/theorems/ee179d03-9cbb-534d-a75b-8392e63f458a
-- title:
--   De Giorgi: divergence RHSOf Field add
-- statement:
--   The divergence-form RHS is additive in the test slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L451-L463
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L451-L463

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

theorem DeGiorgi.divergenceRHSOfField_add
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v₁ v₂ : E → ℝ}
    (hv₁ : MemW1pWitness 2 v₁ Ω)
    (hv₂ : MemW1pWitness 2 v₂ Ω) :
    divergenceRHSOfField F (hv₁.add hv₂) =
      divergenceRHSOfField F hv₁ + divergenceRHSOfField F hv₂ := by sorry
