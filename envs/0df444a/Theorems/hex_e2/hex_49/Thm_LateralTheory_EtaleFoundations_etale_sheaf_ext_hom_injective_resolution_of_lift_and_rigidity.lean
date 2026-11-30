-- Prove2me | Theorems.hex_e2.hex_49.Thm_LateralTheory_EtaleFoundations_etale_sheaf_ext_hom_injective_resolution_of_lift_and_rigidity
-- name    : LateralTheory.EtaleFoundations.etale_sheaf_ext_hom_injective_resolution_of_lift_and_rigidity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:23:20.818969+00:00
-- url     : https://prove2.me/theorems/e2496205-5ce1-57f0-9dd9-efb67f850e53
-- title:
--   Etale Foundations: etale sheaf ext hom injective resolution of lift and rigidity
-- statement:
--   The Etale Foundations construction uses the etale sheaf ext hom injective resolution of lift and rigidity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveHomLiftAlongQuasiIsoUpToHomotopy.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveHomLiftAlongQuasiIsoUpToHomotopy.lean#L16-L22

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
import Definitions.hex_79.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomLiftAlongQuasiIsoUpToHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.etale_sheaf_ext_hom_injective_resolution_of_lift_and_rigidity (hA : LateralTheory.EtaleFoundations.EtaleKInjectiveHomLiftAlongQuasiIsoUpToHomotopy)
    (hB : LateralTheory.EtaleFoundations.EtaleSingleSheafHomotopicMapsToNonnegComplexEqual) : LateralTheory.EtaleFoundations.EtaleKInjectiveHomExtendsAlongQuasiIso := by sorry
