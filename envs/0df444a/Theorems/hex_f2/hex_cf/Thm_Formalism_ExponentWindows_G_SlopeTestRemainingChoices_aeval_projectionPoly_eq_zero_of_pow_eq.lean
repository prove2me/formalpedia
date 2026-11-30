-- Prove2me | Theorems.hex_f2.hex_cf.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_projectionPoly_eq_zero_of_pow_eq
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_eq_zero_of_pow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:47:57.420417+00:00
-- url     : https://prove2.me/theorems/f2cf71b7-e3cc-4287-beca-c093684228cd
-- title:
--   Slope Test Remaining Choices: aeval projection Poly eq zero of pow eq
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval projection Poly eq zero of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L235-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L235-L245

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
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_eq_zero_of_pow_eq (T : Module.End LL W) (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ) (i : ℤ)
    (hi : i ∈ JS) (h0 : i ≠ 0)
    (hT : T ^ (ℓ ^ E) = algebraMap LL (Module.End LL W) ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL)) :
    Polynomial.aeval T (PPoly u ℓ E JS) = 0 := by sorry
