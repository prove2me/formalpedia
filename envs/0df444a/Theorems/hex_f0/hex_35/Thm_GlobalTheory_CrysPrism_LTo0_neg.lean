-- Prove2me | Theorems.hex_f0.hex_35.Thm_GlobalTheory_CrysPrism_LTo0_neg
-- name    : GlobalTheory.CrysPrism.LTo0_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:21.760899+00:00
-- url     : https://prove2.me/theorems/f035b327-4379-57ed-adb6-26b64f0cd12d
-- title:
--   Crys Prism: LTo0 neg
-- statement:
--   The Crys Prism construction uses the LTo0 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSet.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedTwoVariableSubringSubsetGeneratorSet.lean#L19-L20

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_3f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [Fact l.Prime] {a : ℕ} [NeZero a]

theorem GlobalTheory.CrysPrism.LTo0_neg {ι : Type} {w : ι → Wq l a} (h : LTo0 l w) : LTo0 l (-w) := by sorry
