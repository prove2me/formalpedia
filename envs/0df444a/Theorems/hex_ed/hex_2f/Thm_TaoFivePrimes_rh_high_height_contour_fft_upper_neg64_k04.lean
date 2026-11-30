-- Prove2me | Theorems.hex_ed.hex_2f.Thm_TaoFivePrimes_rh_high_height_contour_fft_upper_neg64_k04
-- name    : TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:42:07.440885+00:00
-- url     : https://prove2.me/theorems/ed2f4026-c954-4c4f-a6a3-7c43dadd7f86
-- title:
--   TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k04
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=-64. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_09.hex_fc.Def_TaoFivePrimes_RHHighContourInputRUpperNeg64K04
import Definitions.hex_11.hex_60.Def_TaoFivePrimes_RHHighContourInputIUpperNeg64K04
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_d4.hex_d4.Def_TaoFivePrimes_RHHighContourOutputUpperNeg64K04
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_contour_fft_upper_neg64_k04 :
  RHHighPackedFFT.output RHHighContourInputRUpperNeg64K04.rows.flatten RHHighContourInputIUpperNeg64K04.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighContourOutputUpperNeg64K04.rows.flatten := by sorry
