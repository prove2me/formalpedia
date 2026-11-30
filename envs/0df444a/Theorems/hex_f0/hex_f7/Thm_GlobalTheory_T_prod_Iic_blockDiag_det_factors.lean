-- Prove2me | Theorems.hex_f0.hex_f7.Thm_GlobalTheory_T_prod_Iic_blockDiag_det_factors
-- name    : GlobalTheory.T.prod_Iic_blockDiag_det_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:35.02889+00:00
-- url     : https://prove2.me/theorems/f0f7a849-de50-5098-922c-cfb44e79a78a
-- title:
--   T: prod Iic block Diag det factors
-- statement:
--   The T construction uses the prod Iic block Diag det factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactorsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ProdIicBlockDiagDetFactorsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactors
import Definitions.hex_d7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactorsStatement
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

theorem GlobalTheory.T.prod_Iic_blockDiag_det_factors : ∀ (Φ : Type) [CommMonoid Φ] (p q : ℕ) (tW : Fin p → Φ) (tO : Fin q → Φ) (G : Fin (p + q) → Φ), (∀ (i : Fin (p + q)) (h : (i : ℕ) < p), G i = tW ⟨i, h⟩) → (∀ (i : Fin (p + q)) (h : p ≤ (i : ℕ)), G i = tO ⟨(i : ℕ) - p, by have := i.2; omega⟩) → ∀ i : Fin (p + q), (∀ h : (i : ℕ) < p, ∏ k ∈ Finset.Iic i, G k = ∏ l : Fin ((i : ℕ) + 1), tW (Fin.castLE h l)) ∧ (∀ h : p ≤ (i : ℕ), ∏ k ∈ Finset.Iic i, G k = (∏ l, tW l) * ∏ l : Fin ((i : ℕ) - p + 1), tO (Fin.castLE (by have := i.2; omega) l)) := by sorry
