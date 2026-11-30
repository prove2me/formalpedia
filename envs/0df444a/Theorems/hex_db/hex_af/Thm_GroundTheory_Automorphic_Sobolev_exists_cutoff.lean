-- Prove2me | Theorems.hex_db.hex_af.Thm_GroundTheory_Automorphic_Sobolev_exists_cutoff
-- name    : GroundTheory.Automorphic.Sobolev.exists_cutoff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:53.772734+00:00
-- url     : https://prove2.me/theorems/dbafe84d-513a-4ef2-b0b5-b97dfc46da94
-- title:
--   Sobolev: exists cutoff
-- statement:
--   The Sobolev construction uses the exists cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L141-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L141-L149

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.exists_cutoff (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ tsupport χ ⊆ Metric.ball x₀ R ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), χ x = 1 := by sorry
