-- Prove2me | Theorems.hex_eb.hex_14.Thm_GlobalTheory_casK_isSymmetric_and_form
-- name    : GlobalTheory.casK_isSymmetric_and_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:02:02.112265+00:00
-- url     : https://prove2.me/theorems/eb1477b3-26f8-4000-8c57-43d0bf76c3ae
-- title:
--   Global Theory: cas K is Symmetric and form
-- statement:
--   The Global Theory construction uses the cas K is Symmetric and form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CasKIsSymmetricAndForm.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CasKIsSymmetricAndForm.lean#L21-L39

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_63.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasKIsSymmetricAndForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.casK_isSymmetric_and_form :
    ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool)
      (E : Fin n → Fin n → Module.End ℂ M), KUnit ε E →
      LinearMap.IsSymmetric (CasK ε E) ∧
        ∀ x, (⟪x, CasK ε E x⟫_ℂ).re = ∑ a, ∑ b, if ε a = ε b then ‖E a b x‖ ^ 2 else 0 := by sorry
