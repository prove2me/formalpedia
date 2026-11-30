-- Prove2me | Theorems.hex_f4.hex_d8.Thm_MazurTransfer_order27_certificate_tlDSq_s0
-- name    : MazurTransfer.order27_certificate_tlDSq_s0
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T13:24:48.075981+00:00
-- url     : https://prove2.me/theorems/f4d8be39-9343-4892-b862-d177e9b081a1
-- title:
--   Order-27 polynomial reduction certificate: tlDSq_s0
-- statement:
--   This theorem packages the complete polynomial equalities specified below for rational values of the family parameter and the indicated coordinate. Each equality retains its stated vanishing-polynomial hypothesis, if any; every coefficient is fixed by the imported literal data. These are equality certificates modulo the trisection or kernel-cubic equation, not existence assertions. The named downstream consumer is the construction of the third rational hauptmodul leg in the unconditional order-27 exclusion. Formalization note: the package is precisely the conjunction of the fully quantified original tlDSq_s0 identities in DenominatorSquare.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c: MazurTorsion/Kubert/OrderTwentySevenLegStagesA/DenominatorSquare.lean, tlDSq_s0. Complete original proof commands and Apache-2.0 header retained. Quantified statements assembled from Lean signature AST ranges.

import Mathlib
import Definitions.hex_f0.hex_09.Def_MazurTransfer_OrderTwentySevenLegs
import Definitions.hex_06.hex_0d.Def_MazurTransfer_OrderTwentySevenTrisectionData
import Definitions.hex_0b.hex_03.Def_MazurTransfer_OrderTwentySevenPolynomialData0
import Definitions.hex_bb.hex_bf.Def_MazurTransfer_OrderTwentySevenPolynomialData1
import Definitions.hex_3d.hex_44.Def_MazurTransfer_OrderTwentySevenPolynomialData2
import Definitions.hex_54.hex_32.Def_MazurTransfer_OrderTwentySevenPolynomialData3
import Definitions.hex_b3.hex_34.Def_MazurTransfer_OrderTwentySevenPolynomialData4
import Definitions.hex_58.hex_c3.Def_MazurTransfer_OrderTwentySevenPolynomialData5

open MazurTorsion.Kubert

theorem MazurTransfer.order27_certificate_tlDSq_s0 :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlD0 f ξ + tlD1 f ξ) * (tlD0 f ξ + tlD1 f ξ) =
      (((tlDSqP0c0 f ξ + tlDSqP0c1 f ξ) + (tlDSqP0c2 f ξ + tlDSqP0c3 f ξ)) + ((tlDSqP0c4 f
        ξ + tlDSqP0c5 f ξ) + (tlDSqP0c6 f ξ + tlDSqP0c7 f ξ))) + (tlDSqP0c8 f ξ +
        tlDSqP0c9 f ξ)) := by sorry
