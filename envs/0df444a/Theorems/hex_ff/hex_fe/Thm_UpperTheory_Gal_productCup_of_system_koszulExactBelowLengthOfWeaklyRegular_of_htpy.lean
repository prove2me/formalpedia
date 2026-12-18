-- Prove2me | Theorems.hex_ff.hex_fe.Thm_UpperTheory_Gal_productCup_of_system_koszulExactBelowLengthOfWeaklyRegular_of_htpy
-- name    : UpperTheory.Gal.productCup_of_system.koszulExactBelowLengthOfWeaklyRegular_of_htpy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:32:12.073057+00:00
-- url     : https://prove2.me/theorems/fffe4656-5583-5288-b5a7-5823722a8130
-- title:
--   product Cup of system: koszul Exact Below Length Of Weakly Regular of htpy
-- statement:
--   The product Cup of system construction uses the koszul Exact Below Length Of Weakly Regular of htpy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulExactWeaklyRegular.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulExactWeaklyRegular.lean#L138-L140

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_56.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
import Definitions.hex_25.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RelativeK1Module
import Definitions.hex_dd.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
import Theorems.hex_34.hex_c8.Thm_UpperTheory_Reformulated_B_KoszulComplexHomotopy_koszulExactBelowLengthOfWeaklyRegular_of_htpy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct Pointwise

theorem UpperTheory.Gal.productCup_of_system.koszulExactBelowLengthOfWeaklyRegular_of_htpy :
    Htpy → KoszulExactBelowLengthOfWeaklyRegular := by sorry
