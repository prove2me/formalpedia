-- Prove2me | Theorems.hex_f8.hex_94.Thm_GroundTheory_PAdicHodge_free_of_injective_linearMap_pi
-- name    : GroundTheory.PAdicHodge.free_of_injective_linearMap_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:36.465798+00:00
-- url     : https://prove2.me/theorems/f894e28d-eb9b-52fa-a8e9-62cf0b137afb
-- title:
--   PAdic Hodge: free of injective linear Map pi
-- statement:
--   The PAdic Hodge construction uses the free of injective linear Map pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L71-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L71-L109

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]

theorem GroundTheory.PAdicHodge.free_of_injective_linearMap_pi (n : ℕ) :
    ∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] (f : M →ₗ[R] (Fin n → R)),
      Function.Injective f → Module.Free R M := by sorry
