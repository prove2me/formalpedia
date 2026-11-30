-- Prove2me | Theorems.hex_fd.hex_0d.Thm_TaoFivePrimes_rh_batch01_height_fft_computation06
-- name    : TaoFivePrimes.rh_batch01_height_fft_computation06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:31:17.205079+00:00
-- url     : https://prove2.me/theorems/fd0deb26-26ad-4016-b1a7-2ec6411eafcd
-- title:
--   TaoFivePrimes.rh_batch01_height_fft_computation06
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order6. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_bc.hex_66.Def_TaoFivePrimes_RHBatch01FFTInputR06
import Definitions.hex_4a.hex_9a.Def_TaoFivePrimes_RHBatch01FFTInputI06
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_61.hex_8d.Def_TaoFivePrimes_RHBatch01FFTPositive06
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_fft_computation06 :
  RHHighPackedFFT.output RHBatch01FFTInputR06.rows.flatten RHBatch01FFTInputI06.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01FFTPositive06.rows.flatten := by sorry
