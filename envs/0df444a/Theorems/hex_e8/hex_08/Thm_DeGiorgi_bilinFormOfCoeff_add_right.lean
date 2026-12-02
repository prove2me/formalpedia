-- Prove2me | Theorems.hex_e8.hex_08.Thm_DeGiorgi_bilinFormOfCoeff_add_right
-- name    : DeGiorgi.bilinFormOfCoeff_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:50:27.65142+00:00
-- url     : https://prove2.me/theorems/e808e1d7-f057-5883-8b76-63261fbd0cea
-- title:
--   De Giorgi: bilin Form Of Coeff add right
-- statement:
--   The bilinear form is additive in the right slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L300-L313
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L300-L313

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

theorem DeGiorgi.bilinFormOfCoeff_add_right
    {Ω : Set E} {u v₁ v₂ : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv₁ : MemW1pWitness 2 v₁ Ω)
    (hv₂ : MemW1pWitness 2 v₂ Ω) :
    bilinFormOfCoeff A hu (hv₁.add hv₂) =
      bilinFormOfCoeff A hu hv₁ + bilinFormOfCoeff A hu hv₂ := by sorry
