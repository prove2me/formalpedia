-- Prove2me | Theorems.hex_f3.hex_28.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Neg_rep_pp
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.Neg.rep_pp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T21:09:47.801899+00:00
-- url     : https://prove2.me/theorems/f3284444-d7e0-4121-8308-5c071b817d70
-- title:
--   Neg: rep pp
-- statement:
--   The Neg construction uses the rep pp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/HenselQuad.lean#L92-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/HenselQuad.lean#L92-L113

import Mathlib
import Definitions.hex_8c.hex_a4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_HenselQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq.J.Neg

theorem Formalism.L2.PairingIndexBounds.Eq.J.Neg.rep_pp (q d : ℕ) (hq : q.Prime) (hd : d.Prime) (hq8 : q % 8 = 3) (hqd : q ≠ d) (p k : ℕ) (hp : p.Prime) :
    Rep q d (p ^ k) := by sorry
