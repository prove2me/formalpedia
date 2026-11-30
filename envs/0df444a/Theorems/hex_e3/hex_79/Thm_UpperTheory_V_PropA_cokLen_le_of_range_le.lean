-- Prove2me | Theorems.hex_e3.hex_79.Thm_UpperTheory_V_PropA_cokLen_le_of_range_le
-- name    : UpperTheory.V.PropA.cokLen_le_of_range_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:29.595146+00:00
-- url     : https://prove2.me/theorems/e3791529-e655-4690-ac5c-680f4a26ccc6
-- title:
--   Prop A: cok Len le of range le
-- statement:
--   The Prop A construction uses the cok Len le of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/CokLenLeOfRangeLe.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/CokLenLeOfRangeLe.lean#L28-L30

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable (l : ℕ) [Fact l.Prime]
variable {l} {X : Type} [AddCommGroup X] [Module ℤ_[l] X]

theorem UpperTheory.V.PropA.cokLen_le_of_range_le {f g : Module.End ℤ_[l] X} (h : LinearMap.range g ≤ LinearMap.range f) :
    cokLen f ≤ cokLen g := by sorry
