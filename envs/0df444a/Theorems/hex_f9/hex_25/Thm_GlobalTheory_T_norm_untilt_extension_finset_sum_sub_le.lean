-- Prove2me | Theorems.hex_f9.hex_25.Thm_GlobalTheory_T_norm_untilt_extension_finset_sum_sub_le
-- name    : GlobalTheory.T.norm_untilt_extension_finset_sum_sub_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:10:42.780524+00:00
-- url     : https://prove2.me/theorems/f925041c-7f00-5ddf-8a34-6bcd09db7771
-- title:
--   T: norm untilt extension finset sum sub le
-- statement:
--   The T construction uses the norm untilt extension finset sum sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltExtensionFinsetSumSubLeStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltExtensionFinsetSumSubLeStatement.lean#L7-L11

import Mathlib
import Definitions.hex_39.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltExtensionFinsetSumSubLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_de.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltExtensionFinsetSumSubLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_untilt_extension_finset_sum_sub_le : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] (ι : Fl l →+* F) (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ (α : Type) (s : Finset α) (z : α → F) (R : ℝ), 0 ≤ R → (∀ a ∈ s, ‖z a‖ ≤ R) →
      ‖tsh (∑ a ∈ s, z a) - ∑ a ∈ s, tsh (z a)‖ ≤ ‖(l : ℂ_[l])‖ * R := by sorry
