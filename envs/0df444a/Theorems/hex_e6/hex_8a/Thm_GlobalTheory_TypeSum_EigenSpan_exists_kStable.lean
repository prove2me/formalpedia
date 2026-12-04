-- Prove2me | Theorems.hex_e6.hex_8a.Thm_GlobalTheory_TypeSum_EigenSpan_exists_kStable
-- name    : GlobalTheory.TypeSum.EigenSpan.exists_kStable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:55.344517+00:00
-- url     : https://prove2.me/theorems/e68acb31-fd19-5410-8752-882976b65bc4
-- title:
--   Eigen Span: exists k Stable
-- statement:
--   The Eigen Span construction uses the exists k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsOrthonormalEigen.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsOrthonormalEigen.lean#L43-L52

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
import Definitions.hex_b9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsOrthonormalEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.EigenSpan
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.EigenSpan.exists_kStable {p : ℕ} {x : Fin p → H} (hx : ∀ j, IsKFin ε σ (x j)) :
    ∃ F : Submodule ℂ H, FiniteDimensional ℂ F ∧ IsKStableOn ε σ F ∧ ∀ j, x j ∈ F := by sorry
