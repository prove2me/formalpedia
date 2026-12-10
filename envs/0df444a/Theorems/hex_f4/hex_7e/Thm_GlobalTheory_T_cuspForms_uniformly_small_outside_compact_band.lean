-- Prove2me | Theorems.hex_f4.hex_7e.Thm_GlobalTheory_T_cuspForms_uniformly_small_outside_compact_band
-- name    : GlobalTheory.T.cuspForms_uniformly_small_outside_compact_band
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:17:35.044992+00:00
-- url     : https://prove2.me/theorems/f47ef1ce-f18f-554c-b58c-0218fb7754a1
-- title:
--   T: cusp Forms uniformly small outside compact band
-- statement:
--   The T construction uses the cusp Forms uniformly small outside compact band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsUniformlySmallOutsideCompactBandStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsUniformlySmallOutsideCompactBandStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBand
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspForms_uniformly_small_outside_compact_band : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : Set (GA E a), IsCompact C ∧ C ⊆ band E a ∧ ∀ g ∈ band E a, (∃ γ : GL (Fin a) E, ratGL E a γ * g ∈ C) ∨ ∀ φ ∈ Submodule.span ℂ (formsGL E a L W X N), IsCuspidal φ.1 → ∀ M : ℝ, (∀ h ∈ band E a, ‖φ.1 h‖ ≤ M) → ‖φ.1 g‖ ≤ ε * M := by sorry
