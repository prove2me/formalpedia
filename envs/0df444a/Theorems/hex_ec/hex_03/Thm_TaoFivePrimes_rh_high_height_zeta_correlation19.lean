-- Prove2me | Theorems.hex_ec.hex_03.Thm_TaoFivePrimes_rh_high_height_zeta_correlation19
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation19
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:37:02.811319+00:00
-- url     : https://prove2.me/theorems/ec032bca-eb7d-463f-b2f0-541e069de730
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation19
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order19, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_5b.hex_d9.Def_TaoFivePrimes_RHHighFFTPositive19
import Definitions.hex_8d.hex_6d.Def_TaoFivePrimes_RHHighZetaCorrelationOutput19

theorem TaoFivePrimes.rh_high_height_zeta_correlation19 :
  RHHighZetaCorrelation.output 19 RHHighFFTPositive19.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput19.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive19.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive19.rows.flatten j).2|≤(2:Int)^100 := by sorry
