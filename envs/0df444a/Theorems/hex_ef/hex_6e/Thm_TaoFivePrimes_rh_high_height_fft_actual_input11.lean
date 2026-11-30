-- Prove2me | Theorems.hex_ef.hex_6e.Thm_TaoFivePrimes_rh_high_height_fft_actual_input11
-- name    : TaoFivePrimes.rh_high_height_fft_actual_input11
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:04:09.216983+00:00
-- url     : https://prove2.me/theorems/ef6e4613-87c9-4d86-937c-97ba0465d3fa
-- title:
--   TaoFivePrimes.rh_high_height_fft_actual_input11
-- statement:
--   All16384 order11 chirped FFT input pairs are exactly the128-bit rational gamma algorithm normalized to80 bits, multiplied by the80-bit indexed chirps. Ordinary sequential16-entry kernel checks are joined to all32 accepted normalized-moment arithmetic packets. This exact arithmetic equality requires separate analytic error and FFT-soundness proofs before a sign or count conclusion.
-- source:
--   Platt DOI10.1090/mcom/3198 and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_64.hex_ba.Def_TaoFivePrimes_RHHighFFTInputR11
import Definitions.hex_2a.hex_3a.Def_TaoFivePrimes_RHHighFFTInputI11

theorem TaoFivePrimes.rh_high_height_fft_actual_input11 :
  ∀ i : Nat,i<16384 →
  let m:=RHHighMomentArithmetic.moment i (RHHighGammaArithmetic.compute i) 11
  let c:=RHHighFFTArithmeticBase.chirp i
  (m.1*c.1+m.2*c.2,m.2*c.1-m.1*c.2)=
    ((((((RHHighFFTInputR11.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166,
     (((((RHHighFFTInputI11.rows[i/512]?).getD [])[i%512]?).getD 0:Nat):Int)-2^166) := by sorry
