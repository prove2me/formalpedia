-- Prove2me | Theorems.hex_ea.hex_14.Thm_GroundTheory_PAdicHodge_FrobeniusLift_eventually_phi
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.eventually_phi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:01:33.068046+00:00
-- url     : https://prove2.me/theorems/ea14c12f-7cbd-526b-a093-d2740d686fc7
-- title:
--   Frobenius Lift: eventually phi
-- statement:
--   The Frobenius Lift construction uses the eventually phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L783-L786
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L783-L786

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}

theorem GroundTheory.PAdicHodge.FrobeniusLift.eventually_phi (f : Robba K) : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), F.r₀ ≤ ρ ∧ ρ < 1 ∧
    ConvergesAt f.coeff (ρ ^ F.q) ∧ ConvergesAt (F.phi f).coeff ρ := by sorry
