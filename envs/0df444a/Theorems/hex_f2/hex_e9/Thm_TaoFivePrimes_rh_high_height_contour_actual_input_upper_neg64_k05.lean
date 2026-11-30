-- Prove2me | Theorems.hex_f2.hex_e9.Thm_TaoFivePrimes_rh_high_height_contour_actual_input_upper_neg64_k05
-- name    : TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:23:01.21114+00:00
-- url     : https://prove2.me/theorems/f2e99156-0775-4e8b-be6e-21f066eb44b9
-- title:
--   TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k05
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_3b.hex_99.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K05
import Definitions.hex_eb.hex_22.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K05
import Definitions.hex_f9.hex_be.Def_TaoFivePrimes_RHHighContourSpectrumUpperNeg64K05

theorem TaoFivePrimes.rh_high_height_contour_actual_input_upper_neg64_k05 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHHighContourSpectrumUpperNeg64K05.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHHighContourInputRUpperNeg64K05.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHHighContourInputIUpperNeg64K05.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHHighContourInputRUpperNeg64K05.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHHighContourInputIUpperNeg64K05.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
