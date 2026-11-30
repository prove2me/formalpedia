-- Prove2me | Theorems.hex_fd.hex_60.Thm_QEC_Coding_BalancedProduct_PKDistance_exists_two_mul_binaryOverlap_cyclicShift_le
-- name    : QEC.Coding.BalancedProduct.PKDistance.exists_two_mul_binaryOverlap_cyclicShift_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:02:13.796216+00:00
-- url     : https://prove2.me/theorems/fd606914-6f23-4b93-834e-ae93315eab6c
-- title:
--   PKDistance: exists two mul binary Overlap cyclic Shift le
-- statement:
--   PK20's finite averaging step: some cyclic shift has overlap at most half
--   the total word weight.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L242-L272
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L242-L272

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w

theorem QEC.Coding.BalancedProduct.PKDistance.exists_two_mul_binaryOverlap_cyclicShift_le
    {I : Type u} {G : Type v} [Group G]
    [Fintype I] [Fintype G]
    (z : Word (ZMod 2) (I × G))
    (hhalf : ∀ i, 2 * fibreWeight z i ≤ Fintype.card G) :
    ∃ t : G, 2 * binaryOverlap z (cyclicShift t z) ≤ HammingWeight z := by sorry
