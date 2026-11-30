-- Prove2me | Theorems.hex_e4.hex_71.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_neg64_k05_slice02
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T09:17:30.178112+00:00
-- url     : https://prove2.me/theorems/e471a548-19cf-4d32-92f4-cbe4dcf32525
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice02
-- statement:
--   Exact chirped input identities and167-bit magnitude bounds for the1 nonzero sparse real-spectrum positions beginning at1024. Ordinary sequential16-entry kernel checks; no analytic, sign, count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f4.hex_39.Def_TaoFivePrimes_RHBatch01ContourInputRUpperNeg64K05
import Definitions.hex_ec.hex_23.Def_TaoFivePrimes_RHBatch01ContourInputIUpperNeg64K05
import Definitions.hex_b3.hex_c7.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperNeg64K05

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_neg64_k05_slice02 :
 ∀i:Nat,i<1 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperNeg64K05.rows.flatten RHHighFFTArithmeticBase.chirp (1024+i)=
  ((((((RHBatch01ContourInputRUpperNeg64K05.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166,
   (((((RHBatch01ContourInputIUpperNeg64K05.rows[2]?).getD [])[i]?).getD 0:Nat):Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperNeg64K05.rows[2]?).getD [])[i]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperNeg64K05.rows[2]?).getD [])[i]?).getD 0)≤2^167 := by sorry
