-- Prove2me | Theorems.hex_f6.hex_b2.Thm_GlobalTheory_CompanionTheory_AnForm_isPsh_of_dense_compl
-- name    : GlobalTheory.CompanionTheory.AnForm.isPsh_of_dense_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:06:09.662872+00:00
-- url     : https://prove2.me/theorems/f6b26604-bc78-43f3-8269-550fa17f3bb5
-- title:
--   An Form: is Psh of dense compl
-- statement:
--   The An Form construction uses the is Psh of dense compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshExtensionAcrossClosedDense.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshExtensionAcrossClosedDense.lean#L10-L45

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b4.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshExtensionAcrossClosedDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnForm

theorem GlobalTheory.CompanionTheory.AnForm.isPsh_of_dense_compl : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (B : Set X) (Q Q' : LocPot X), IsClosed B → Dense Bᶜ → (∀ x, Q'.U x = Q.U x) → (∀ x, A.SmoothOn (Q'.U x) (Q'.φ x)) → (∀ x, ∀ y ∈ Q.U x, y ∉ B → Q'.φ x y = Q.φ x y) → IsPshOn A Bᶜ Q → IsPsh A Q' := by sorry
