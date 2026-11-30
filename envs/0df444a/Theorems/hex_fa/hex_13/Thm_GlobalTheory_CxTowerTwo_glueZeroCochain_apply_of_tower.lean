-- Prove2me | Theorems.hex_fa.hex_13.Thm_GlobalTheory_CxTowerTwo_glueZeroCochain_apply_of_tower
-- name    : GlobalTheory.CxTowerTwo.glueZeroCochain_apply_of_tower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:14.43854+00:00
-- url     : https://prove2.me/theorems/fa13f220-b052-59a5-a58a-408ad9a9d028
-- title:
--   Cx Tower Two: glue Zero Cochain apply of tower
-- statement:
--   The Cx Tower Two construction uses the glue Zero Cochain apply of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L177-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L177-L190

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C] {Q : ℕ → ObjectProperty C}
variable (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (M : Coef C)
include hQ

theorem GlobalTheory.CxTowerTwo.glueZeroCochain_apply_of_tower (g : ∀ n, (M.res (Q n).ι).c0)
    (hc : ∀ n (T : C) (h : Q n T) (k : Q (n + 1) T), g (n + 1) ⟨T, k⟩ = g n ⟨T, h⟩)
    (m : ℕ) (T : C) (h : Q m T) : glue0 hex M g T = g m ⟨T, h⟩ := by sorry
