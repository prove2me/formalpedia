-- Prove2me | Theorems.hex_f0.hex_43.Thm_ReciprocityTheory_PTheta_sphereQuadraticPositivity_quad_transpose
-- name    : ReciprocityTheory.PTheta.sphereQuadraticPositivity.quad_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:09:41.84417+00:00
-- url     : https://prove2.me/theorems/f043f1e0-58e1-45eb-890d-5117fa7b6e68
-- title:
--   sphere Quadratic Positivity: quad transpose
-- statement:
--   The sphere Quadratic Positivity construction uses the quad transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ThetaQuasiPeriods/NormInvSmulMemSphere.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ThetaQuasiPeriods/NormInvSmulMemSphere.lean#L16-L19

import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ThetaQuasiPeriods_NormInvSmulMemSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Matrix
open ReciprocityTheory ReciprocityTheory.PTheta ReciprocityTheory.PTheta.sphereQuadraticPositivity
variable {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.PTheta.sphereQuadraticPositivity.quad_transpose (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by sorry
