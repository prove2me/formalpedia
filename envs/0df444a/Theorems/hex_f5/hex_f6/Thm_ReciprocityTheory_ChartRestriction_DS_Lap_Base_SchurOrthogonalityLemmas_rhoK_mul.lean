-- Prove2me | Theorems.hex_f5.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_rhoK_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.rhoK_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:10:48.01426+00:00
-- url     : https://prove2.me/theorems/f5f66991-7b9e-5097-8a51-d925172b0bb5
-- title:
--   Schur Orthogonality Lemmas: rho K mul
-- statement:
--   The Schur Orthogonality Lemmas construction uses the rho K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/RootSumApply.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/RootSumApply.lean#L175-L179

import Definitions.hex_77.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqSmulHighestWeightOfIsWeight
import Definitions.hex_28.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RootSumApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Λ : Fin (2 * r + k + 1) → ℝ} (T : S7.KType ε Λ)

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.rhoK_mul (hε : ∀ a : Fin (2 * r + k + 1), a.val < k → ε a = true) {a b : Matrix (Fin k) (Fin k) ℂ}
    (ha : a ∈ Matrix.unitaryGroup (Fin k) ℂ) (hb : b ∈ Matrix.unitaryGroup (Fin k) ℂ) (v : T.V) :
    rhoK (k := k) (r := r) T (a * b) v = rhoK (k := k) (r := r) T a (rhoK (k := k) (r := r) T b v) := by sorry
