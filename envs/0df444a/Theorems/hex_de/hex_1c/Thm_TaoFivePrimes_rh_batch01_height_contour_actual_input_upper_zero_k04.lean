-- Prove2me | Theorems.hex_de.hex_1c.Thm_TaoFivePrimes_rh_batch01_height_contour_actual_input_upper_zero_k04
-- name    : TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_zero_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T23:47:49.448881+00:00
-- url     : https://prove2.me/theorems/de1c8b38-1a39-48d5-8dd7-16f6ab3970f6
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_zero_k04
-- statement:
--   The existing exact16384-entry chirped contour-input identities and magnitude bounds. All five nonzero slices are checked by ordinary16-entry Lean kernel proofs in this single source; the zero middle uses the existing generic argument. No analytic, sign, count, or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_0a.hex_2e.Def_TaoFivePrimes_RHBatch01ContourInputRUpperZeroK04
import Definitions.hex_dc.hex_ac.Def_TaoFivePrimes_RHBatch01ContourInputIUpperZeroK04
import Definitions.hex_d4.hex_b4.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperZeroK04

theorem TaoFivePrimes.rh_batch01_height_contour_actual_input_upper_zero_k04 :
 ∀ i : Nat,i<16384 →
 RHHighContourVector.raw RHBatch01ContourSpectrumUpperZeroK04.rows.flatten RHHighFFTArithmeticBase.chirp i=
  (((((RHBatch01ContourInputRUpperZeroK04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166,
   ((((RHBatch01ContourInputIUpperZeroK04.rows[i/512]?).getD [])[i%512]?).getD 0:Int)-2^166) ∧
  ((((RHBatch01ContourInputRUpperZeroK04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 ∧
  ((((RHBatch01ContourInputIUpperZeroK04.rows[i/512]?).getD [])[i%512]?).getD 0)≤2^167 := by sorry
