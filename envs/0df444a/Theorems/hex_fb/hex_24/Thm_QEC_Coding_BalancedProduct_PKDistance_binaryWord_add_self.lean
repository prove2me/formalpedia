-- Prove2me | Theorems.hex_fb.hex_24.Thm_QEC_Coding_BalancedProduct_PKDistance_binaryWord_add_self
-- name    : QEC.Coding.BalancedProduct.PKDistance.binaryWord_add_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:58:15.749381+00:00
-- url     : https://prove2.me/theorems/fb24e866-158b-4db1-811f-8ade11f04a07
-- title:
--   PKDistance: binary Word add self
-- statement:
--   A binary word added to itself vanishes coordinatewise.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L395-L403
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L395-L403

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

theorem QEC.Coding.BalancedProduct.PKDistance.binaryWord_add_self
    {ι : Type u} (z : Word (ZMod 2) ι) : z + z = 0 := by sorry
