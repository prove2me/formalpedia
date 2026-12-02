-- Prove2me | Theorems.hex_ea.hex_97.Thm_DeGiorgi_bilinForm_coercive
-- name    : DeGiorgi.bilinForm_coercive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:52.550011+00:00
-- url     : https://prove2.me/theorems/ea975ec6-55f7-5713-a9e3-239103518886
-- title:
--   De Giorgi: bilin Form coercive
-- statement:
--   The weak bilinear form is coercive with respect to the `L²` gradient
--   seminorm.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L161-L191
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L161-L191

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinForm_coercive
    {Ω : Set E} {u : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) :
    A.lam * ∫ x, ‖hu.weakGrad x‖ ^ (2 : ℕ) ∂(volume.restrict Ω) ≤
      bilinFormOfCoeff A hu hu := by sorry
