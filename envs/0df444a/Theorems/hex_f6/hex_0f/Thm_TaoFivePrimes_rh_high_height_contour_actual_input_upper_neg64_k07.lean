-- Prove2me | Theorems.hex_f6.hex_0f.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_neg64_k07
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:54:21.836989+00:00
-- url     : https://prove2.me/theorems/f60f60ae-508d-4d08-8383-f4d30c023a81
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_02.hex_27.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K07
import Definitions.hex_70.hex_74.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K07
import Definitions.hex_fe.hex_8a.Def_TaoFivePrimes_RHHighContourSpectrumUpperNeg64K07

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k07 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHHighContourSpectrumUpperNeg64K07.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHHighContourInputRUpperNeg64K07.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHHighContourInputIUpperNeg64K07.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHHighContourInputRUpperNeg64K07.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperNeg64K07.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
