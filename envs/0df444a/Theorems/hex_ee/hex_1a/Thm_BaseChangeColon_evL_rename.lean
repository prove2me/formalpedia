-- Prove2me | Theorems.hex_ee.hex_1a.Thm_BaseChangeColon_evL_rename
-- name    : BaseChangeColon.evL_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:13.979653+00:00
-- url     : https://prove2.me/theorems/ee1a1a24-f65e-4e53-bb21-0d4c0a9f9488
-- title:
--   Base Change Colon: ev L rename
-- statement:
--   The Base Change Colon construction uses the ev L rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L29-L33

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

theorem BaseChangeColon.evL_rename (e : σ → σ') (φ : (σ' →₀ ℕ) → ℝ) (H : MvPolynomial σ ℝ) :
    evL φ (rename e H) = evL (fun μ => φ (μ.mapDomain e)) H := by sorry
