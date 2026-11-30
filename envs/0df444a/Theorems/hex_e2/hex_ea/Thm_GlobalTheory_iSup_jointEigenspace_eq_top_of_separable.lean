-- Prove2me | Theorems.hex_e2.hex_ea.Thm_GlobalTheory_iSup_jointEigenspace_eq_top_of_separable
-- name    : GlobalTheory.iSup_jointEigenspace_eq_top_of_separable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:29.242981+00:00
-- url     : https://prove2.me/theorems/e2ea9025-c821-4d9b-8379-0b8eff981b72
-- title:
--   Global Theory: i Sup joint Eigenspace eq top of separable
-- statement:
--   The Global Theory construction uses the i Sup joint Eigenspace eq top of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingSemisimpleEigenspacesSpan.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingSemisimpleEigenspacesSpan.lean#L7-L17

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_be.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingSemisimpleEigenspacesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.iSup_jointEigenspace_eq_top_of_separable : ∀ (C : Type) [Field C] [IsAlgClosed C] (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (I : Type) (T : I → Module.End C V), (∀ a b, Commute (T a) (T b)) → (∀ a, ∃ f : Polynomial C, f.Separable ∧ Polynomial.aeval (T a) f = 0) → (⨆ χ : I → C, ⨅ a : I, Module.End.eigenspace (T a) (χ a)) = ⊤ := by sorry
