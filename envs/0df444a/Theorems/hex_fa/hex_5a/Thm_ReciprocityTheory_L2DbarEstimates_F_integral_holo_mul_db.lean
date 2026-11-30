-- Prove2me | Theorems.hex_fa.hex_5a.Thm_ReciprocityTheory_L2DbarEstimates_F_integral_holo_mul_db
-- name    : ReciprocityTheory.L2DbarEstimates.F.integral_holo_mul_db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:35.525253+00:00
-- url     : https://prove2.me/theorems/fa5aecb8-7504-5f27-933e-ce249149d70f
-- title:
--   F: integral holo mul db
-- statement:
--   The F construction uses the integral holo mul db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L201-L210

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.integral_holo_mul_db (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (F : M → ℂ) (hF : Holo n z F) (φ : M → ℂ) (hφ : IsTest n z φ)
    (j : Fin n) : ∫ x, F x * db n z j φ x ∂vol n z = 0 := by sorry
