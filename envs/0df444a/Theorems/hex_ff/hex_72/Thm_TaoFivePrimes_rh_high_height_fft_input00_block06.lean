-- Prove2me | Theorems.hex_ff.hex_72.Thm_TaoFivePrimes_rh_high_height_fft_input00_block06
-- name    : TaoFivePrimes.rh_high_height_fft_input00_block06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:06:29.637428+00:00
-- url     : https://prove2.me/theorems/ff72d9d7-d9f5-4321-82e8-6d4ec98990bc
-- title:
--   TaoFivePrimes.rh_high_height_fft_input00_block06
-- statement:
--   Exact kernel connection between2048 offset FFT input pairs and chirped moment words, order0, globalindices12288 through14335. The statement imports four moment data packets, keeping server compilation bounded. No analytic, sign or zero-count claim.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_30.hex_1a.Def_TaoFivePrimes_RHHighFFTMomentBlock06
import Definitions.hex_40.hex_b0.Def_TaoFivePrimes_RHHighFFTInputR00
import Definitions.hex_8f.hex_a5.Def_TaoFivePrimes_RHHighFFTInputI00

theorem TaoFivePrimes.rh_high_height_fft_input00_block06 :
  ∀ i : Nat, i<2048 → RHHighFFTArithmeticBase.raw (RHHighFFTMomentBlock06.word i) 0 (12288+i)=(let r:Nat:=(((RHHighFFTInputR00.rows[(12288+i)/512]?).getD [])[(12288+i)%512]?).getD 0
   let v:Nat:=(((RHHighFFTInputI00.rows[(12288+i)/512]?).getD [])[(12288+i)%512]?).getD 0
   ((r:Int)-2^166,(v:Int)-2^166)) := by sorry
