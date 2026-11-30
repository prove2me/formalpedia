-- Prove2me | Theorems.hex_fe.hex_76.Thm_LateralTheory_Fix_EtaleKummerClassExplicitCocycle_resSec
-- name    : LateralTheory.Fix.EtaleKummerClassExplicitCocycle.resSec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:58:47.976556+00:00
-- url     : https://prove2.me/theorems/fe762127-009b-4ad6-be11-ba87a86af687
-- title:
--   Etale Kummer Class Explicit Cocycle: res Sec
-- statement:
--   The Etale Kummer Class Explicit Cocycle construction uses the res Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/HoldsOf.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/HoldsOf.lean#L21-L21

import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf
import Definitions.hex_54.hex_55.Def_Development_EtaleCohomology_TateTwists_KumNatPf
import Definitions.hex_9b.hex_a7.Def_Development_EtaleCohomology_TateTwists_KumUniqPf
import Definitions.hex_b8.hex_ef.Def_Development_EtaleCohomology_TateTwists_KumMulCocPf
import Definitions.hex_48.hex_10.Def_Development_EtaleCohomology_TateTwists_KumPowCocPf
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Definitions.hex_bd.hex_68.Def_Development_EtaleCohomology_TateTwists_ExactLocPf
import Definitions.hex_19.hex_53.Def_Development_EtaleCohomology_TateTwists_Delta
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_c3.hex_4d.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalBasicPropertiesHold
import Definitions.hex_04.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTorsorRootsOfUnityListTorsionExistsOf
import Definitions.hex_2c.hex_aa.Def_Development_EtaleCohomology_TateTwists_HoldsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fix LateralTheory.Fix.EtaleKummerClassExplicitCocycle
open LateralTheory.EtaleFoundations

theorem LateralTheory.Fix.EtaleKummerClassExplicitCocycle.resSec : EtaleInjectiveResolutionSectionsLocallyExact := by sorry
