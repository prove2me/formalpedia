-- Prove2me | Theorems.hex_ea.hex_4b.Thm_GlobalTheory_T_exists_powerSeries_ringHom_of_isAdicComplete
-- name    : GlobalTheory.T.exists_powerSeries_ringHom_of_isAdicComplete
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:05.023662+00:00
-- url     : https://prove2.me/theorems/ea4bb554-6fbc-566f-90ea-a4eb16c8ddc0
-- title:
--   T: exists power Series ring Hom of is Adic Complete
-- statement:
--   The T construction uses the exists power Series ring Hom of is Adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesRingHomOfIsAdicCompleteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesRingHomOfIsAdicCompleteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomOfIsAdicComplete
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_d3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomOfIsAdicCompleteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_powerSeries_ringHom_of_isAdicComplete : ∀ (W : Type) [CommRing W] (C : Type) [CommRing C] (J : Ideal C), IsAdicComplete J C → ∀ (ω : W →+* C) (v : C) (e : ℕ), v ^ e ∈ J → ∃ σ : W⟦X⟧ →+* C, (∀ w, σ (PowerSeries.C w) = ω w) ∧ σ X = v := by sorry
