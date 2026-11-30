-- Prove2me | Theorems.hex_e0.hex_40.Thm_GlobalTheory_T_unitary_lie_algebra_spanned
-- name    : GlobalTheory.T.unitary_lie_algebra_spanned
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:33:11.284792+00:00
-- url     : https://prove2.me/theorems/e0405a14-4bad-4502-ab0c-6ced47749059
-- title:
--   T: unitary lie algebra spanned
-- statement:
--   The T construction uses the unitary lie algebra spanned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpannedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpannedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
import Mathlib
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_lie_algebra_spanned : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ), A.det ≠ 0 → ∀ v : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ, LinearIndependent ℝ v → (∀ i, (v i)ᵀ * A + A * (v i).map (starRingEnd ℂ) = 0 ∧ (v i).trace = 0) → ∀ Y : Matrix (Fin r) (Fin r) ℂ, Yᵀ * A + A * Y.map (starRingEnd ℂ) = 0 → Y.trace = 0 → Y ∈ Submodule.span ℝ (Set.range v) := by sorry
