-- Prove2me | Theorems.hex_e0.hex_c6.Thm_UpperTheory_Gal_productCup_of_system_redK_of
-- name    : UpperTheory.Gal.productCup_of_system.redK_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:11.882044+00:00
-- url     : https://prove2.me/theorems/e0c6e1bd-7189-5762-8462-68f9e4fe8754
-- title:
--   product Cup of system: red K of
-- statement:
--   The product Cup of system construction uses the red K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TraceMemRB.lean#L29-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TraceMemRB.lean#L29-L86

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_f2.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceMemRB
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

theorem UpperTheory.Gal.productCup_of_system.redK_of :
    RedK := by sorry
