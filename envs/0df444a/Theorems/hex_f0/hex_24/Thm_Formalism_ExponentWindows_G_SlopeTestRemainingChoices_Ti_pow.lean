-- Prove2me | Theorems.hex_f0.hex_24.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_pow
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:27:34.922084+00:00
-- url     : https://prove2.me/theorems/f0248652-8dfe-5231-9549-253a2a7b18ef
-- title:
--   Slope Test Remaining Choices: Ti pow
-- statement:
--   The Slope Test Remaining Choices construction uses the Ti pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L410-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L410-L415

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
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_pow (Lev : Level LL Ks Δ) (N : ℕ) (h : ∀ x : Ks, (⇑Lev.σ)^[N] x = x) (i : ℤ) :
    Ti Lev D i ^ N =
      algebraMap LL (Module.End LL (Ks ⊗[LL] D)) ((Lev.u ^ (i * (N : ℤ)) : LLˣ) : LL) := by sorry
