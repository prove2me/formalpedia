-- Prove2me | Theorems.hex_fb.hex_f0.Thm_CompanionTheory_WaveGrid_SpanBall_mem_spanStep_of_eq
-- name    : CompanionTheory.WaveGrid.SpanBall.mem_spanStep_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:46.209987+00:00
-- url     : https://prove2.me/theorems/fbf0cd83-478c-510d-9112-eed552d76657
-- title:
--   Span Ball: mem span Step of eq
-- statement:
--   The Span Ball construction uses the mem span Step of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L91-L97

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Theorems.hex_8b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qb1_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P PI.UpqRep Matrix CompanionTheory.LimBd.Main CompanionTheory.LimBd.SchurHpk
open scoped InnerProductSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem CompanionTheory.WaveGrid.SpanBall.mem_spanStep_of_eq {μ : Fin (2 * r + k + 1) → ℝ} {φ ψ ψ' : B.Mat k r → ℂ} (hφ : IsCoef k r ε μ φ)
    (hψ' : ψ' ∈ spanOn k r ε μ (steps _)) (h : ∀ g ∈ B.GV k r, ψ g = ψ' g) : ψ ∈ spanOn k r ε μ (steps _) := by sorry
