-- Prove2me | Theorems.hex_f5.hex_9d.Thm_CompanionTheory_WaveGrid_SpanBall_letterStep
-- name    : CompanionTheory.WaveGrid.SpanBall.letterStep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:37.856083+00:00
-- url     : https://prove2.me/theorems/f59d8ec9-c70c-59ae-b24f-717069f306d7
-- title:
--   Span Ball: letter Step
-- statement:
--   The Span Ball construction uses the letter Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L99-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L99-L127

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

theorem CompanionTheory.WaveGrid.SpanBall.letterStep {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} (hZ : ZuckT t) (hZd : ZuckDualT t) {μ : Fin (2 * r + k + 1) → ℝ}
    {h : ℝ} {q φ : B.Mat k r → ℂ} (hq : IsLetter k r q) (hφ : IsCoef k r ε μ φ) (hg : PI.ZuckTensor.GapAtLeast ε μ h)
    (hlt : t _ ε + 1 < h) : q * φ ∈ spanOn k r ε μ (steps _) := by sorry
