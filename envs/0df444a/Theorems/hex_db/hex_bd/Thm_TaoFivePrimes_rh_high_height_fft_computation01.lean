-- Prove2me | Theorems.hex_db.hex_bd.Thm_TaoFivePrimes_rh_high_height_fft_computation01
-- name    : TaoFivePrimes.rh_high_height_fft_computation01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T02:41:52.708871+00:00
-- url     : https://prove2.me/theorems/dbbd39f2-86ec-4fee-abae-1b09b123a202
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation01
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order1. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_ed.hex_db.Def_TaoFivePrimes_RHHighFFTInputR01
import Definitions.hex_57.hex_35.Def_TaoFivePrimes_RHHighFFTInputI01
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_37.hex_c1.Def_TaoFivePrimes_RHHighFFTPositive01
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation01 :
  RHHighPackedFFT.output RHHighFFTInputR01.rows.flatten RHHighFFTInputI01.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive01.rows.flatten := by sorry
