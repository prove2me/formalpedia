-- Prove2me | Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LKRes_ResSplit_pow_sub_one_ne_zero
-- name    : GlobalTheory.LKRes.ResSplit.pow_sub_one_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:46:13.000429+00:00
-- url     : https://prove2.me/theorems/f6c4ce96-948a-578a-a0c5-d243d7f6a837
-- title:
--   Res Split: pow sub one ne zero
-- statement:
--   The Res Split construction uses the pow sub one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L10-L12

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_78.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit

theorem GlobalTheory.LKRes.ResSplit.pow_sub_one_ne_zero (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r) : p ^ r - 1 ≠ 0 := by sorry
