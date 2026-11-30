-- Prove2me | Theorems.hex_fb.hex_5c.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagFirst_intertwines
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_diagFirst_intertwines
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:48.13815+00:00
-- url     : https://prove2.me/theorems/fb5c9757-e943-5cf3-8d63-a45a0da762f4
-- title:
--   Symmetrization: sym Map diag First intertwines
-- statement:
--   The Symmetrization construction uses the sym Map diag First intertwines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L924-L945
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L924-L945

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_diagFirst_intertwines : ∀ (n : ℕ) (α β : P) (z : Tens R P S.W n),
    S.E (Sum.inl α) (Sum.inl β) (S.mu n z) = S.mu n (diagX k S.w α β z) := by sorry
