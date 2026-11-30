-- Prove2me | Theorems.hex_f8.hex_7b.Thm_GlobalTheory_T_dbar_adjoint_gauge_reframe_compat
-- name    : GlobalTheory.T.dbar_adjoint_gauge_reframe_compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:45.123803+00:00
-- url     : https://prove2.me/theorems/f87b3850-168e-528c-8b3a-9f051b26697f
-- title:
--   T: dbar adjoint gauge reframe compat
-- statement:
--   The T construction uses the dbar adjoint gauge reframe compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompatStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompatStatement.lean#L9-L10

import Mathlib
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dbar_adjoint_gauge_reframe_compat : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → DifferentiableOn ℝ s (cov B g) → ∀ P ∈ cov B g, dbarAdj τ (fun Q => h (reframe τ γ Q)) (gauge n τ γ s) P = frameAt n τ γ P.1 (dbarAdj (fun b => moeb γ (τ b)) h s (reframe τ γ P)) := by sorry
