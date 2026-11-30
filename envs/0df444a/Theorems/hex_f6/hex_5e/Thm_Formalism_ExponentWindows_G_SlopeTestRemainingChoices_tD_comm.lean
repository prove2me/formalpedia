-- Prove2me | Theorems.hex_f6.hex_5e.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_comm
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:31:56.189088+00:00
-- url     : https://prove2.me/theorems/f65eac60-98ee-5a29-8045-de67ba14fe99
-- title:
--   Slope Test Remaining Choices: t D comm
-- statement:
--   The Slope Test Remaining Choices construction uses the t D comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L173-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L173-L178

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_comm (σ τ : Ks ≃ₐ[LL] Ks) (h : ∀ x, σ (τ x) = τ (σ x)) (v : Ks ⊗[LL] D) :
    tD D σ (tD D τ v) = tD D τ (tD D σ v) := by sorry
