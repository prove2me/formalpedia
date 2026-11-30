-- Prove2me | Theorems.hex_dd.hex_00.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k01
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T21:21:36.197563+00:00
-- url     : https://prove2.me/theorems/dd006fa5-3c40-432b-a9ef-e0460386369c
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k01
-- statement:
--   Exact input identities and integer magnitude bounds for all16384 proposed contour FFT inputs, checked in sequential16-entry blocks. A separate analytic spectrum enclosure and DFT soundness theorem are required for any sign, winding or zero-count claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_04.hex_75.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K01
import Definitions.hex_01.hex_82.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K01
import Definitions.hex_35.hex_b9.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K01

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k01 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K01.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHBatch01ContourInputRUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHBatch01ContourInputIUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K01.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
