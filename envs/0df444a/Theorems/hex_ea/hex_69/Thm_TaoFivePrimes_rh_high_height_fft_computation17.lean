-- Prove2me | Theorems.hex_ea.hex_69.Thm_TaoFivePrimes_rh_high_height_fft_computation17
-- name    : TaoFivePrimes.rh_high_height_fft_computation17
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:48:24.41759+00:00
-- url     : https://prove2.me/theorems/ea690ef2-16cf-404c-a818-735198062e4b
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation17
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order17. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5d.hex_1f.Def_TaoFivePrimes_RHHighFFTInputR17
import Definitions.hex_a4.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI17
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_7d.hex_3c.Def_TaoFivePrimes_RHHighFFTPositive17
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation17 :
  RHHighPackedFFT.output RHHighFFTInputR17.rows.flatten RHHighFFTInputI17.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive17.rows.flatten := by sorry
