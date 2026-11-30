-- Prove2me | Theorems.hex_e9.hex_12.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_arithmetic30
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic30
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T21:37:47.282932+00:00
-- url     : https://prove2.me/theorems/e9126048-4c18-4327-9c90-d2ace3652be2
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic30
-- statement:
--   Exact finite arithmetic for Dirichlet terms46081 through47616. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_27.hex_6f.Def_TaoFivePrimes_RHBatch01DirichletArithmetic
import Definitions.hex_01.hex_d4.Def_TaoFivePrimes_RHBatch01DirichletValues30

theorem TaoFivePrimes.rh_batch01_height_dirichlet_arithmetic30 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 46081+16*c+j
  let v := RHBatch01DirichletArithmetic.compute n
  let p : Nat := (((RHBatch01DirichletValues30.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHBatch01DirichletArithmetic.guard n v=true ∧
  2*(RHBatch01DirichletArithmetic.delta n).natAbs+2^100≤RHBatch01LogData.D ∧ RHBatch01DirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHBatch01DirichletArithmetic.bin n=p/(2^160)^3 := by sorry
