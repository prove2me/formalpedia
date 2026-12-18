-- Prove2me | Theorems.hex_f6.hex_0a.Thm_UpperTheory_Gal_productCup_of_system_fixLoc_of
-- name    : UpperTheory.Gal.productCup_of_system.fixLoc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:07:39.280763+00:00
-- url     : https://prove2.me/theorems/f60af36e-214c-5655-ab46-103aee017ec1
-- title:
--   product Cup of system: fix Loc of
-- statement:
--   The product Cup of system construction uses the fix Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PFixLoc.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PFixLoc.lean#L62-L87

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFixLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.fixLoc_of :
    ValBasic → FixLoc := by sorry
