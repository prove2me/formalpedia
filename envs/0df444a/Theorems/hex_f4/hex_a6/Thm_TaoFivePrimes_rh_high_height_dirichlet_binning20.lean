-- Prove2me | Theorems.hex_f4.hex_a6.Thm_TaoFivePrimes_rh_high_height_dirichlet_binning20
-- name    : TaoFivePrimes.rh_high_height_dirichlet_binning20
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:29:50.225466+00:00
-- url     : https://prove2.me/theorems/f4a6b4b6-e8b2-4ec7-b981-346697dd5764
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_binning20
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms30721 through32256. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_62.hex_49.Def_TaoFivePrimes_RHHighDirichletValues20
import Definitions.hex_ac.hex_e5.Def_TaoFivePrimes_RHHighDirichletBins20

theorem TaoFivePrimes.rh_high_height_dirichlet_binning20 :
  RHHighDirichletBinning.bins RHHighDirichletValues20.rows.flatten=
    RHHighDirichletBins20.values.map RHHighDirichletBinning.decode := by sorry
