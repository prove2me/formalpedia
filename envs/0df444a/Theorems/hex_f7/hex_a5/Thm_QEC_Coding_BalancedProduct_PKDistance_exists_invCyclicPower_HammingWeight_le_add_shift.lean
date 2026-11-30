-- Prove2me | Theorems.hex_f7.hex_a5.Thm_QEC_Coding_BalancedProduct_PKDistance_exists_invCyclicPower_HammingWeight_le_add_shift
-- name    : QEC.Coding.BalancedProduct.PKDistance.exists_invCyclicPower_HammingWeight_le_add_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:02:20.052769+00:00
-- url     : https://prove2.me/theorems/f7a55df0-07d2-47c6-a414-dbe06e54d4c0
-- title:
--   PKDistance: exists inv Cyclic Power Hamming Weight le add shift
-- statement:
--   Opposite-orientation canonical-index form of the autocorrelation lemma.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L315-L332
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L315-L332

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

theorem QEC.Coding.BalancedProduct.PKDistance.exists_invCyclicPower_HammingWeight_le_add_shift
    {I : Type u} [Fintype I]
    (q : Nat) [NeZero q]
    (z : Word (ZMod 2) (I × Cyclic.CyclicGroup q))
    (hhalf : ∀ i, 2 * fibreWeight z i ≤ q) :
    ∃ t < q, HammingWeight z ≤ HammingWeight
      (z + cyclicShift ((Cyclic.cyclicGenerator q)⁻¹ ^ t) z) := by sorry
