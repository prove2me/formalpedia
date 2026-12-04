-- Prove2me | Theorems.hex_e1.hex_40.Thm_GroundTheory_Global_differentiable_discr_cpow_mul_gamma_inv
-- name    : GroundTheory.Global.differentiable_discr_cpow_mul_gamma_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:16:32.420173+00:00
-- url     : https://prove2.me/theorems/e140319b-c2a2-56c4-8377-375ef45f4aee
-- title:
--   Global: differentiable discr cpow mul gamma inv
-- statement:
--   The Global construction uses the differentiable discr cpow mul gamma inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L91-L96

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)

theorem GroundTheory.Global.differentiable_discr_cpow_mul_gamma_inv :
    Differentiable ℂ fun s : ℂ ↦ ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) *
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)⁻¹ := by sorry
