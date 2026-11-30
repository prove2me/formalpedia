-- Prove2me | Theorems.hex_de.hex_b1.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_sum_mem_bc
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_mem_bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:18.551002+00:00
-- url     : https://prove2.me/theorems/deb12fa8-fe3c-4388-84f2-7376e4b63b6d
-- title:
--   Slope Test Remaining Choices: sum mem bc
-- statement:
--   The Slope Test Remaining Choices construction uses the sum mem bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L617-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L617-L625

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_mem_bc (σ : Ks ≃ₐ[LL] Ks) (N : ℕ) (X : Submodule LL D) {v : Ks ⊗[LL] D}
    (hv : v ∈ X.baseChange Ks) :
    (∑ k ∈ Finset.range N, (tD D σ ^ k) v) ∈ X.baseChange Ks := by sorry
