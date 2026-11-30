-- Prove2me | Theorems.hex_ff.hex_86.Thm_GlobalTheory_LoopV_ExpGroup_expT_eq
-- name    : GlobalTheory.LoopV.ExpGroup.expT_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:11:36.509695+00:00
-- url     : https://prove2.me/theorems/ff86079f-580e-4d5b-965d-c5a363561cbe
-- title:
--   Exp Group: exp T eq
-- statement:
--   The Exp Group construction uses the exp T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExponentialUnipotentStabilizer.lean#L61-L73

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LoopV.ExpGroup.expT_eq {x : Matrix (Fin N) (Fin N) K} (hx : x ∈ fil K N 1) :
    expT x = 1 + x + ∑ k ∈ Finset.range N, (((k + 2).factorial : K))⁻¹ • x ^ (k + 2) := by sorry
