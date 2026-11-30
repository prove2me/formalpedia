-- Prove2me | Theorems.hex_f0.hex_c5.Thm_TaoFivePrimes_rh_high_height_dirichlet_arithmetic20
-- name    : TaoFivePrimes.rh_high_height_dirichlet_arithmetic20
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:58:44.682721+00:00
-- url     : https://prove2.me/theorems/f0c58b02-9e71-42c1-a2dd-befef46c6da5
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_arithmetic20
-- statement:
--   Exact finite arithmetic for Dirichlet terms30721 through32256. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_21.Def_TaoFivePrimes_RHHighDirichletArithmetic
import Definitions.hex_62.hex_49.Def_TaoFivePrimes_RHHighDirichletValues20

theorem TaoFivePrimes.rh_high_height_dirichlet_arithmetic20 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 30721+16*c+j
  let v := RHHighDirichletArithmetic.compute n
  let p : Nat := (((RHHighDirichletValues20.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHHighDirichletArithmetic.guard n v=true ∧
  2*(RHHighDirichletArithmetic.delta n).natAbs+2^100≤RHHighLogData.D ∧ RHHighDirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.bin n=p/(2^160)^3 := by sorry
