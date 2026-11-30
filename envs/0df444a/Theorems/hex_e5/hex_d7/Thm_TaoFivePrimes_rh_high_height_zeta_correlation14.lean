-- Prove2me | Theorems.hex_e5.hex_d7.Thm_TaoFivePrimes_rh_high_height_zeta_correlation14
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation14
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:34:17.642584+00:00
-- url     : https://prove2.me/theorems/e5d78b66-01d4-499c-affc-3cfd52b4ff9e
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation14
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order14, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_44.hex_46.Def_TaoFivePrimes_RHHighFFTPositive14
import Definitions.hex_e4.hex_5a.Def_TaoFivePrimes_RHHighZetaCorrelationOutput14

theorem TaoFivePrimes.rh_high_height_zeta_correlation14 :
  RHHighZetaCorrelation.output 14 RHHighFFTPositive14.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput14.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive14.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive14.rows.flatten j).2|≤(2:Int)^100 := by sorry
