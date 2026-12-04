-- Prove2me | Theorems.hex_e8.hex_a7.Thm_GlobalTheory_LeviCut_resT_lpMinor_ge
-- name    : GlobalTheory.LeviCut.resT_lpMinor_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:29:44.307485+00:00
-- url     : https://prove2.me/theorems/e8a7a8c6-4396-562a-b5ce-be561c3df664
-- title:
--   Levi Cut: res T lp Minor ge
-- statement:
--   The Levi Cut construction uses the res T lp Minor ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L24-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylHighestWeightRestrictionBlockDiagonal.lean#L24-L59

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_bf.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylHighestWeightRestrictionBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.resT_lpMinor_ge (p q u : ℕ) (h1 : p + u ≤ p + q) (h2 : p + u ≤ p + q) (hu : u ≤ q) :
    resT ℚ p q (lpMinor ℚ (p + u) h1 h2) = lpMinor ℚ p le_rfl le_rfl ⊗ₜ[ℚ] lpMinor ℚ u hu hu := by sorry
