-- Prove2me | Theorems.hex_e8.hex_00.Thm_GlobalTheory_TransInvSchwartz_dim_le_one
-- name    : GlobalTheory.TransInvSchwartz.dim_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:57:15.81487+00:00
-- url     : https://prove2.me/theorems/e80080fc-cabb-533a-a508-29f2a414e2a7
-- title:
--   Trans Inv Schwartz: dim le one
-- statement:
--   The Trans Inv Schwartz construction uses the dim le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantSchwartzUnique.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantSchwartzUnique.lean#L61-L89

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_76.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZeroStatement
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped FourierTransform SchwartzMap InnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.TransInvSchwartz

theorem GlobalTheory.TransInvSchwartz.dim_le_one : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ μ' : SchwartzMap V ℂ →L[ℂ] ℂ),
    (∀ (a : V) (f g : SchwartzMap V ℂ), ⇑g = (fun x => f (x + a)) → μ g = μ f) →
    (∀ (a : V) (f g : SchwartzMap V ℂ), ⇑g = (fun x => f (x + a)) → μ' g = μ' f) →
    μ ≠ 0 → ∃ c : ℂ, μ' = c • μ := by sorry
