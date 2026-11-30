-- Prove2me | Theorems.hex_ef.hex_13.Thm_UpperTheory_Gal_Schur_pairSplit
-- name    : UpperTheory.Gal.Schur.pairSplit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:49.013532+00:00
-- url     : https://prove2.me/theorems/ef136a37-87cf-536a-bd04-6aa2ea02edb9
-- title:
--   Schur: pair Split
-- statement:
--   The Schur construction uses the pair Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PPairSplit.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/PPairSplit.lean#L6-L31

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
import Definitions.hex_e6.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PPairSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur

theorem UpperTheory.Gal.Schur.pairSplit :
    PairSplit := by sorry
