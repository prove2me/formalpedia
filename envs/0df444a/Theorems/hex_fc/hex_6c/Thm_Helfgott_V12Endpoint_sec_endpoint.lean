-- Prove2me | Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
-- name    : Helfgott.V12Endpoint.sec_endpoint
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:19:51.707539+00:00
-- url     : https://prove2.me/theorems/fc6c9735-135c-5a9d-bac2-106c9c8105f8
-- title:
--   V12 secondary-term upper-endpoint certificate
-- statement:
--   On an interval $15.6\le a\le L\le b$, certified upper bounds for the logarithm and radicals occurring in the V12 secondary expression imply a uniform bound
--
--   $$
--   \mathrm{a1SEC}(L)\le s.
--   $$
--
--   The parameters $r_A,r_B,r_C,r_D,r_I,w,s$ record the radical and aggregate majorants. This isolates the secondary-term endpoint calculation needed by finite-subdivision proofs of the case-(a1) estimate.
-- source:
--   https://github.com/calr3/ternary-goldbach; reusable endpoint component for a direct finite-subdivision proof of the existing V12 case-(a1) intervals.

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

namespace Helfgott.V12Endpoint

theorem sec_endpoint {L a b u₃ rA rB rC rI rD w s : ℝ}
    (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (h₃ : Real.log (2 * b) ≤ u₃)
    (hrA : √(b + 0.9809) ≤ rA)
    (hrB : √(2 * b - 7.1106) ≤ rB)
    (hrC : √(b - 1.0986) ≤ rC)
    (hrI₀ : 0 < rI) (hrI : rI ^ 2 ≤ a - 1.0986)
    (hrD : √(2 * b) ≤ rD)
    (hw₀ : 0 ≤ w) (hw : 0.24083 * (1.7882 * u₃ + 0.9549) / 2 ≤ w ^ 2)
    (hs : 4 * (0.49075 * (2.44949 / 4 * (1.01489 * 2.0795 * rA) +
        0.007143 * (rB * (b - 6.0119)) +
        1.73207 * (rC + 1 / rI) + 0.028572 * rB)) +
      8 * 1.4262 * 1.73207 * 0.347013 +
      4 * w * (0.057144 + 0.13418 * rD) ≤ s) :
    a1SEC L ≤ s := by sorry

end Helfgott.V12Endpoint
