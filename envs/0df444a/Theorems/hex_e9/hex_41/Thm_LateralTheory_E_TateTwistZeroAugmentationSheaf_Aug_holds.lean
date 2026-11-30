-- Prove2me | Theorems.hex_e9.hex_41.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_Aug_holds
-- name    : LateralTheory.E.TateTwistZeroAugmentationSheaf.Aug_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:07.517992+00:00
-- url     : https://prove2.me/theorems/e941d9e0-be06-5b33-adb4-e4b026d6c00c
-- title:
--   Tate Twist Zero Augmentation Sheaf: Aug holds
-- statement:
--   The Tate Twist Zero Augmentation Sheaf construction uses the Aug holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L78-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugHolds.lean#L78-L78

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_5b.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_AugHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TateTwistZeroAugmentationSheaf
variable (q : ℕ)

theorem LateralTheory.E.TateTwistZeroAugmentationSheaf.Aug_holds : LateralTheory.E.TateTwistZeroAugmentationBijective.Aug := by sorry
