-- Prove2me | Theorems.hex_dd.hex_08.Thm_GlobalTheory_UltrametricLineBounds_chord
-- name    : GlobalTheory.UltrametricLineBounds.chord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:16.983101+00:00
-- url     : https://prove2.me/theorems/dd08bb18-f65d-4be6-a258-19ee45773e03
-- title:
--   Ultrametric Line Bounds: chord
-- statement:
--   The Ultrametric Line Bounds construction uses the chord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L186-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L186-L274

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.UltrametricLineBounds.chord {A B x₁ x₂ y₁ y₂ l : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hM : 1 < M) (hx₁ : M ≤ ‖x₁‖) (hx₂ : M ≤ ‖x₂‖)
    (c₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (c₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hl : (x₁ ≠ x₂ ∧ l * (x₁ - x₂) = y₁ - y₂) ∨
      (x₁ = x₂ ∧ y₁ = y₂ ∧ 2 * y₁ ≠ 0 ∧ l * (2 * y₁) = 3 * x₁ ^ 2 + A)) :
    M ≤ ‖l ^ 2 - x₁ - x₂‖ ∧
      ‖(l ^ 2 - x₁ - x₂) / (-(l * (l ^ 2 - x₁ - x₂ - x₁) + y₁)) - x₁ / y₁ - x₂ / y₂‖ ≤ M⁻¹ := by sorry
