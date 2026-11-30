-- Prove2me | Theorems.hex_e9.hex_1e.Thm_TaoFivePrimes_rh_high_height_zeta_correlation21
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation21
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:04:07.416524+00:00
-- url     : https://prove2.me/theorems/e91e9c85-fd76-406d-a568-ae89458f8db5
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation21
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order21, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_93.hex_9e.Def_TaoFivePrimes_RHHighFFTPositive21
import Definitions.hex_f9.hex_b0.Def_TaoFivePrimes_RHHighZetaCorrelationOutput21

theorem TaoFivePrimes.rh_high_height_zeta_correlation21 :
  RHHighZetaCorrelation.output 21 RHHighFFTPositive21.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput21.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive21.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive21.rows.flatten j).2|≤(2:Int)^100 := by sorry
