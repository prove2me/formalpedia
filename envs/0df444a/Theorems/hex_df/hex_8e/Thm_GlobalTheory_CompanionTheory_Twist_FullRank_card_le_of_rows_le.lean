-- Prove2me | Theorems.hex_df.hex_8e.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_card_le_of_rows_le
-- name    : GlobalTheory.CompanionTheory.Twist.FullRank.card_le_of_rows_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:56.335389+00:00
-- url     : https://prove2.me/theorems/df8e4d44-1591-484f-9545-4b6fbac793a2
-- title:
--   Full Rank: card le of rows le
-- statement:
--   The Full Rank construction uses the card le of rows le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L139-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L139-L207

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}

theorem GlobalTheory.CompanionTheory.Twist.FullRank.card_le_of_rows_le (R : Subring E) [Nonempty ι] (ε : ι → E →+* ℂ)
    (hprod : ∀ z ∈ R, z ≠ 0 → 1 ≤ ∏ i, ‖ε i z‖) {d n₀ : ℕ} (hn₀ : 0 < n₀)
    (A : ι → Matrix (Fin a) (Fin a) ℂ) (hA : ∀ i, ‖(A i).det‖ = 1) {T : ℝ} (hT : 1 ≤ T)
    (F : Finset (Matrix (Fin d) (Fin a) E))
    (hF : ∀ γ ∈ F, γ.rank = a ∧ (∀ i j, (n₀ : E) * γ i j ∈ R) ∧
      ∀ k, ‖rowMap ε A (γ k)‖ ≤ T) :
    (F.card : ℝ) ≤ ((1 + 2 * ((n₀ : ℝ) ^ a * a.factorial)) * T ^ (a + 1)) ^
      (Module.finrank ℝ (ι → Fin a → ℂ) * d) := by sorry
