-- Prove2me | Theorems.hex_e2.hex_e3.Thm_GlobalTheory_T_finrank_isotropic_le_card
-- name    : GlobalTheory.T.finrank_isotropic_le_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:06.396637+00:00
-- url     : https://prove2.me/theorems/e2e301e8-5955-46c2-9e97-bc958d76ed24
-- title:
--   T: finrank isotropic le card
-- statement:
--   The T construction uses the finrank isotropic le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIsotropicLeCardStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankIsotropicLeCardStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCard
import Mathlib
import Definitions.hex_dd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_isotropic_le_card : ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (L : Submodule K ((κ → K) × (κ → K))), (∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) → Module.finrank K L ≤ Fintype.card κ := by sorry
