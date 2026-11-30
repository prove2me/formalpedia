-- Prove2me | Theorems.hex_f5.hex_bb.Thm_GlobalTheory_T_sum_isotypicProjectors_eq_id
-- name    : GlobalTheory.T.sum_isotypicProjectors_eq_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:23:17.197513+00:00
-- url     : https://prove2.me/theorems/f5bb9967-d517-566b-8a13-7b27895d26c8
-- title:
--   T: sum isotypic Projectors eq id
-- statement:
--   The T construction uses the sum isotypic Projectors eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqIdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumIsotypicProjectorsEqIdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqId
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_24.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_isotypicProjectors_eq_id : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (v : Vec K a ι), ∑ c : ZMod e, GlobalTheory.CokerL.isoProj Δ c v = v := by sorry
