-- Prove2me | Theorems.hex_fe.hex_cf.Thm_GlobalTheory_AnPer_Charts_eq_zero_of_cst_composable
-- name    : GlobalTheory.AnPer.Charts.eq_zero_of_cst_composable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:45.057682+00:00
-- url     : https://prove2.me/theorems/fecf597b-5031-5a12-b6bd-e91fc3d73c3f
-- title:
--   Charts: eq zero of cst composable
-- statement:
--   The Charts construction uses the eq zero of cst composable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterFunctionEqZeroOfComposable.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterFunctionEqZeroOfComposable.lean#L22-L34

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_2e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts

theorem GlobalTheory.AnPer.Charts.eq_zero_of_cst_composable : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
    (K : Charts F), K.Rich → ∀ (l m : Λ) (p : Hol F.V),
    (∀ (k k' k'' : K.K), K.le l k' k → K.le m k'' k' → K.cst k'' p = 0) → p = 0 := by sorry
