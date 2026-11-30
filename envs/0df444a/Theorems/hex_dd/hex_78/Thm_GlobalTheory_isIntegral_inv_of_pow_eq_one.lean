-- Prove2me | Theorems.hex_dd.hex_78.Thm_GlobalTheory_isIntegral_inv_of_pow_eq_one
-- name    : GlobalTheory.isIntegral_inv_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:36.662022+00:00
-- url     : https://prove2.me/theorems/dd7861b8-d662-599f-acea-9b4e52b78746
-- title:
--   Global Theory: is Integral inv of pow eq one
-- statement:
--   The Global Theory construction uses the is Integral inv of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatLatSmulLeOfIsIntegral.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatLatSmulLeOfIsIntegral.lean#L8-L12

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatLatSmulLeOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree
open GlobalTheory

theorem GlobalTheory.isIntegral_inv_of_pow_eq_one {K : Type} [Field K] {u : K} {n : ℕ} (hn : 0 < n) (hu : u ^ n = 1) :
    IsIntegral ℤ u⁻¹ := by sorry
