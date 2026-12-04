-- Prove2me | Theorems.hex_f6.hex_81.Thm_GlobalTheory_T_exists_contDiff_comp_of_locally_smooth_compactSupport
-- name    : GlobalTheory.T.exists_contDiff_comp_of_locally_smooth_compactSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:59:22.096796+00:00
-- url     : https://prove2.me/theorems/f6810072-642e-5f3a-a32e-2d1da8f7aa95
-- title:
--   T: exists cont Diff comp of locally smooth compact Support
-- statement:
--   The T construction uses the exists cont Diff comp of locally smooth compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlueSmoothOfCompactSupportStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlueSmoothOfCompactSupportStatement.lean#L9-L10

import Mathlib
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupport
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_42.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DixmierMalliavinLie
import Definitions.hex_c4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransChartSymmApply
import Definitions.hex_65.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_contDiff_comp_of_locally_smooth_compactSupport : ∀ (H : Type) [TopologicalSpace H] (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (c : H → X) (f : H → ℂ), Continuous c → HasCompactSupport f → (∀ a, ∃ V : Set X, IsOpen V ∧ c a ∈ V ∧ ∃ Φ : X → ℂ, ContDiffOn ℝ ∞ Φ V ∧ ∀ g, c g ∈ V → f g = Φ (c g)) → ∃ Φ : X → ℂ, ContDiff ℝ ∞ Φ ∧ ∀ g, f g = Φ (c g) := by sorry
