-- Prove2me | Theorems.hex_f1.hex_70.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_coeff_mem
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_coeff_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:26:28.367418+00:00
-- url     : https://prove2.me/theorems/f170b0f0-ff7f-4fb9-aa64-29bbfe9874f6
-- title:
--   Slope Test Remaining Choices: polynomial action coeff mem
-- statement:
--   The Slope Test Remaining Choices construction uses the polynomial action coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L590-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L590-L606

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_coeff_mem (Lev : Level LL Ks Δ) (ℓ s E : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) (hE : s ≤ E) (JS : Finset ℤ)
    (X X' : ℤ → Submodule LL D) (hI : ∀ i, X i ≠ X' i → i ∈ JS) (f : Amb LL Ks D)
    (hf : f ∈ Xi Ks X) (i : ℤ) (hi : i ≠ 0 ∨ X 0 = X' 0) :
    cf (Lev.pAct (PPoly Lev.u ℓ E JS) f) i ∈ (X' i).baseChange Ks := by sorry
