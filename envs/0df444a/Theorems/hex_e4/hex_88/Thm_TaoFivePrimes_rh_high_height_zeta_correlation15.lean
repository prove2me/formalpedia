-- Prove2me | Theorems.hex_e4.hex_88.Thm_TaoFivePrimes_rh_high_height_zeta_correlation15
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation15
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:56:17.3574+00:00
-- url     : https://prove2.me/theorems/e488efa7-2a20-4c6f-8219-51fb3bcc957a
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation15
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order15, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_c1.hex_fd.Def_TaoFivePrimes_RHHighFFTPositive15
import Definitions.hex_e8.hex_0a.Def_TaoFivePrimes_RHHighZetaCorrelationOutput15

theorem TaoFivePrimes.rh_high_height_zeta_correlation15 :
  RHHighZetaCorrelation.output 15 RHHighFFTPositive15.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput15.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive15.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive15.rows.flatten j).2|≤(2:Int)^100 := by sorry
