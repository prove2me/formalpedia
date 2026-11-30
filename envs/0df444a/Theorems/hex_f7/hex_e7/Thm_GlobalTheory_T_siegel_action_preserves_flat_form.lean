-- Prove2me | Theorems.hex_f7.hex_e7.Thm_GlobalTheory_T_siegel_action_preserves_flat_form
-- name    : GlobalTheory.T.siegel_action_preserves_flat_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:04.34781+00:00
-- url     : https://prove2.me/theorems/f7e71c15-265a-5145-8ee7-12c4d9731fd8
-- title:
--   T: siegel action preserves flat form
-- statement:
--   The T construction uses the siegel action preserves flat form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionPreservesFlatFormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionPreservesFlatFormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_2c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_action_preserves_flat_form : ∀ g : ℕ, ∀ γ : Sp g, Set.BijOn (actU γ) (cov (siegel g) g) (cov (siegel g) g) ∧ DifferentiableOn ℂ (actU γ) (cov (siegel g) g) ∧ (∀ P ∈ cov (siegel g) g, IsUnit (den γ (tauU P.1)) ∧ tauU (actU γ P).1 = moeb γ (tauU P.1) ∧ flat tauU (actU γ P) = flat tauU P ᵥ* (γ⁻¹).mat ∧ pull (actU γ) (om0 tauU) P = om0 tauU P ∧ (P.2 = 0 → (actU γ P).2 = 0)) := by sorry
