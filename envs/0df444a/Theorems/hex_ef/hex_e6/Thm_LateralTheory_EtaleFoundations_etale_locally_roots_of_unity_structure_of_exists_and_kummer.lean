-- Prove2me | Theorems.hex_ef.hex_e6.Thm_LateralTheory_EtaleFoundations_etale_locally_roots_of_unity_structure_of_exists_and_kummer
-- name    : LateralTheory.EtaleFoundations.etale_locally_roots_of_unity_structure_of_exists_and_kummer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:07.656688+00:00
-- url     : https://prove2.me/theorems/efe67cf0-6a5c-5acb-ba87-2d1881bcfcf5
-- title:
--   Etale Foundations: etale locally roots of unity structure of exists and kummer
-- statement:
--   The Etale Foundations construction uses the etale locally roots of unity structure of exists and kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib.lean#L129-L133

import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_locally_roots_of_unity_structure_of_exists_and_kummer (h1 : EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder) (h4 : EtaleLocallyKummerRootsOfUnits) :
    EtalePrimitiveRootsExistLocally := by sorry
