-- Prove2me | Theorems.hex_dc.hex_c0.Thm_GlobalTheory_AnPer_Charts_exists_cst_of_dw_eq_zero
-- name    : GlobalTheory.AnPer.Charts.exists_cst_of_dw_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:08:50.215796+00:00
-- url     : https://prove2.me/theorems/dcc0a907-774e-543b-90ef-c65344d1c374
-- title:
--   Charts: exists cst of dw eq zero
-- statement:
--   The Charts construction uses the exists cst of dw eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsParameterFunctionOfFibreDerivZero.lean#L27-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsParameterFunctionOfFibreDerivZero.lean#L27-L61

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterFunctionOfFibreDerivZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts

theorem GlobalTheory.AnPer.Charts.exists_cst_of_dw_eq_zero : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
    (K : Charts F), K.Rich → ∀ (a : ∀ k, Hol (K.W k)), (∀ k k' (e : K.le 0 k' k), sh e (a k) = a k') →
    (∀ k i, dw i (a k) = 0) → ∃ p : Hol F.V, ∀ k, a k = K.cst k p := by sorry
