-- Prove2me | Theorems.hex_e0.hex_b8.Thm_Formalism_CL_sum_norm_le
-- name    : Formalism.CL.sum_norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:09:55.810013+00:00
-- url     : https://prove2.me/theorems/e0b84ced-6c70-4a84-874e-3fe222c94ec0
-- title:
--   CL: sum norm le
-- statement:
--   The CL construction uses the sum norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCLower.lean#L15-L17

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.CL.sum_norm_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by sorry
