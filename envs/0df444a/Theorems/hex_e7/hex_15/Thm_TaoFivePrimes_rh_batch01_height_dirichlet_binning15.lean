-- Prove2me | Theorems.hex_e7.hex_15.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_binning15
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_binning15
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T19:19:20.582217+00:00
-- url     : https://prove2.me/theorems/e7158b32-ca65-4c77-bd15-76e2547ff47a
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_binning15
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms23041 through24576. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_2d.hex_64.Def_TaoFivePrimes_RHBatch01DirichletValues15
import Definitions.hex_ee.hex_0f.Def_TaoFivePrimes_RHBatch01DirichletBins15

theorem TaoFivePrimes.rh_batch01_height_dirichlet_binning15 :
  RHHighDirichletBinning.bins RHBatch01DirichletValues15.rows.flatten=
    RHBatch01DirichletBins15.values.map RHHighDirichletBinning.decode := by sorry
