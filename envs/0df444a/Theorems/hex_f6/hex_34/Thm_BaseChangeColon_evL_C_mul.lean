-- Prove2me | Theorems.hex_f6.hex_34.Thm_BaseChangeColon_evL_C_mul
-- name    : BaseChangeColon.evL_C_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:10:25.533667+00:00
-- url     : https://prove2.me/theorems/f634c39c-6f9e-4e14-a815-5953286a1092
-- title:
--   Base Change Colon: ev L C mul
-- statement:
--   The Base Change Colon construction uses the ev L C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L25-L27

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.evL_C_mul (φ : (σ →₀ ℕ) → ℝ) (c : ℝ) (H : MvPolynomial σ ℝ) :
    evL φ (C c * H) = c * evL φ H := by sorry
