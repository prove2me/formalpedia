-- Prove2me | Theorems.hex_f2.hex_d4.Thm_DeGiorgi_divergenceRHSOfField_smul
-- name    : DeGiorgi.divergenceRHSOfField_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:51:31.868607+00:00
-- url     : https://prove2.me/theorems/f2d43c68-b8d9-5f49-b614-e7553b937676
-- title:
--   De Giorgi: divergence RHSOf Field smul
-- statement:
--   The divergence-form RHS is homogeneous in the test slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L477-L483
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L477-L483

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.divergenceRHSOfField_smul
    {Ω : Set E} {F : E → E} (c : ℝ) {v : E → ℝ}
    (hv : MemW1pWitness 2 v Ω) :
    divergenceRHSOfField F (hv.smul c) = c * divergenceRHSOfField F hv := by sorry
