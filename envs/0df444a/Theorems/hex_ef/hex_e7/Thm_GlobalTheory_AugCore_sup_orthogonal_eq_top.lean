-- Prove2me | Theorems.hex_ef.hex_e7.Thm_GlobalTheory_AugCore_sup_orthogonal_eq_top
-- name    : GlobalTheory.AugCore.sup_orthogonal_eq_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:25:11.684422+00:00
-- url     : https://prove2.me/theorems/efe7c158-66d2-5961-b840-f896089a22d7
-- title:
--   Aug Core: sup orthogonal eq top
-- statement:
--   The Aug Core construction uses the sup orthogonal eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean#L121-L133

import Mathlib
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationSpanEqIdOnIrreducibleStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.AugCore.sup_orthogonal_eq_top (S : Γ →* Matrix (Fin 3) (Fin 3) K)
    (B : LinearMap.BilinForm K (Fin 3 → K)) (hB : B.Nondegenerate)
    (hiso : ∀ y : Fin 3 → K, y ≠ 0 → (∀ g, ∃ c : K, S g *ᵥ y = c • y) → B y y ≠ 0)
    {Q : Submodule K (Fin 3 → K)} (hQ : Stable S Q) (hQo : Stable S (B.orthogonal Q)) :
    Q ⊔ B.orthogonal Q = ⊤ := by sorry
