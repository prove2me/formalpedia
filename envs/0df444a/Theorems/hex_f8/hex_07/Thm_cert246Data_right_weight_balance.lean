-- Prove2me | Theorems.hex_f8.hex_07.Thm_cert246Data_right_weight_balance
-- name    : cert246Data.right_weight_balance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:28.123089+00:00
-- url     : https://prove2.me/theorems/f80747a6-ed34-502d-a681-73aa98a85be8
-- title:
--   Carry-free balance of the 1,504 marginal feature weights
-- statement:
--   The signed source contributions from the 1,295 labels and the expected weights of all 1,504 marginal features agree as a packed integer. The combined magnitude bound is strictly below $2^{256}$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/FeatureSound.lean and Kernel/RHS.lean. Direct evaluation of the weight encoding predicate.

import Definitions.hex_c0.hex_3c.Def_PG246_RightIndex
import Definitions.hex_3e.hex_f6.Def_PG246_RightTransform
import Definitions.hex_7f.hex_7b.Def_PG246_PolynomialData

theorem cert246Data.right_weight_balance :
    cert246Data.rhsWeightEncodingCheck 1295 1504 25 10 1023 9 511 128
      (2 ^ 128 - 1) 8 255 256 (2 ^ 256 - 1) 256 cert246Data.sigEnc cert246Data.labelEnc
      cert246Data.rhsSourceLocationT cert246Data.coeffMag cert246Data.rhsWeightT = true := by sorry
