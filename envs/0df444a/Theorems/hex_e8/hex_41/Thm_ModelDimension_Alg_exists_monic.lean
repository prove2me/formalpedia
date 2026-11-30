-- Prove2me | Theorems.hex_e8.hex_41.Thm_ModelDimension_Alg_exists_monic
-- name    : ModelDimension.Alg.exists_monic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:59.669095+00:00
-- url     : https://prove2.me/theorems/e841ecba-c17e-4385-abd6-21f939afffe4
-- title:
--   Alg: exists monic
-- statement:
--   The Alg construction uses the exists monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsRootAdicComplete.lean#L93-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsRootAdicComplete.lean#L93-L138

import Mathlib
import Definitions.hex_dd.hex_71.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsRootAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open ModelDimension ModelDimension.Alg

theorem ModelDimension.Alg.exists_monic {V : Type} [CommRing V] (N : ℕ) [Finite (V ⧸ Ideal.span {(N : V)})] :
    ∃ m : ℕ, ∀ (α : V) (k : ℕ), ∃ P : ℤ[X], P.Monic ∧ P.natDegree = m ∧ (N : V) ^ k ∣ aeval α P := by sorry
