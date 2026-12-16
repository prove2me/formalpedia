-- Prove2me | Theorems.hex_f0.hex_56.Thm_GlobalTheory_T_exists_realBilinForm_eq_sum_additive_image_intForms
-- name    : GlobalTheory.T.exists_realBilinForm_eq_sum_additive_image_intForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:42:04.753055+00:00
-- url     : https://prove2.me/theorems/f05602b2-16c2-596a-a3eb-4a3d875a351c
-- title:
--   T: exists real Bilin Form eq sum additive image int Forms
-- statement:
--   The T construction uses the exists real Bilin Form eq sum additive image int Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntForms
import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealBilinFormEqSumAdditiveImageIntFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_realBilinForm_eq_sum_additive_image_intForms : ∀ {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ), ∃ (n : ℕ) (w : Fin n → ℝ) (Q : Fin n → LinearMap.BilinForm ℤ L), B = ∑ j, w j • toReal (Q j) ∧ ∀ j, ∃ g : ℝ →+ ℝ, ∀ y z, (Q j y z : ℝ) = g (B y z) := by sorry
