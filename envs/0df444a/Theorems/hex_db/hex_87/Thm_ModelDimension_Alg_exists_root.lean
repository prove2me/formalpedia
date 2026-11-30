-- Prove2me | Theorems.hex_db.hex_87.Thm_ModelDimension_Alg_exists_root
-- name    : ModelDimension.Alg.exists_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:49.875156+00:00
-- url     : https://prove2.me/theorems/db87657b-f656-4ae4-86cd-198d2b9c2136
-- title:
--   Alg: exists root
-- statement:
--   The Alg construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsRootAdicComplete.lean#L66-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsRootAdicComplete.lean#L66-L91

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

theorem ModelDimension.Alg.exists_root {V : Type} [CommRing V] [IsLocalRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    (f : V[X]) (α e : V) (he : e ∈ IsLocalRing.maximalIdeal V)
    (h : f.eval α = (f.derivative.eval α) ^ 2 * e) : ∃ β, f.eval β = 0 ∧ e ∣ β - α := by sorry
