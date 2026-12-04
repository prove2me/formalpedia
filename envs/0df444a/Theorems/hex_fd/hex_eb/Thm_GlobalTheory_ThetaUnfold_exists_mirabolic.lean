-- Prove2me | Theorems.hex_fd.hex_eb.Thm_GlobalTheory_ThetaUnfold_exists_mirabolic
-- name    : GlobalTheory.ThetaUnfold.exists_mirabolic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:34.246579+00:00
-- url     : https://prove2.me/theorems/fdeb346a-1224-5ae1-8988-3aa52b9a882b
-- title:
--   Theta Unfold: exists mirabolic
-- statement:
--   The Theta Unfold construction uses the exists mirabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralThetaSeriesUnfoldMirabolic.lean#L50-L62

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CuspRep
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]

theorem GlobalTheory.ThetaUnfold.exists_mirabolic (l : Fin a) :
    ∃ P : Subgroup (GL (Fin a) E), ∀ γ : GL (Fin a) E, γ ∈ P ↔ ∀ j, γ.val l j = if j = l then 1 else 0 := by sorry
