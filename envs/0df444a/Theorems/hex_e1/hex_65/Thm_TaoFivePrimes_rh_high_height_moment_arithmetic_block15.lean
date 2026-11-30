-- Prove2me | Theorems.hex_e1.hex_65.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block15
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block15
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T02:55:09.248396+00:00
-- url     : https://prove2.me/theorems/e1654585-cb22-44a9-9132-25bc5ca3c90b
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block15
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices7680 through8191. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_f1.hex_ed.Def_TaoFivePrimes_RHHighMomentValues15
import Theorems.hex_42.hex_9e.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block14

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block15 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (7680+c*16+j) (RHHighGammaArithmetic.compute (7680+c*16+j)) k =
  (((((((RHHighMomentValues15.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues15.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
