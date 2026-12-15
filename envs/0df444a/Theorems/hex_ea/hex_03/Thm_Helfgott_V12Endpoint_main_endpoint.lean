-- Prove2me | Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
-- name    : Helfgott.V12Endpoint.main_endpoint
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:19:52.178405+00:00
-- url     : https://prove2.me/theorems/ea039def-4614-5edc-ae47-6819cd9b95d2
-- title:
--   V12 principal-term upper-endpoint certificate
-- statement:
--   On an interval $15.6\le a\le L\le b$, let $u_1$ and $u_2$ be certified upper bounds for $\log(b-1.7917)$ and $\log(b-6.0119)$, respectively. If a nonnegative real $m$ satisfies the displayed rational majorization of the V12 principal factors at $b$, then
--
--   $$
--   \sqrt{12\,\mathrm{a1F0}(L)\,\mathrm{a1X0}(L)\,\mathrm{a1B0}(L)}\le m.
--   $$
--
--   This lemma turns endpoint logarithm and square-free factor estimates into a bound for the principal square-root term throughout a subinterval.
-- source:
--   https://github.com/calr3/ternary-goldbach; reusable endpoint component for a direct finite-subdivision proof of the existing V12 case-(a1) intervals.

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

namespace Helfgott.V12Endpoint

theorem main_endpoint {L a b u₁ u₂ m : ℝ}
    (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (h₁ : Real.log (b - 1.7917) ≤ u₁)
    (h₂ : Real.log (b - 6.0119) ≤ u₂)
    (hm₀ : 0 ≤ m)
    (hm : 12 * (1.7882 * u₁ + 0.9549) *
      ((b - 8.09) + (b - 1.0986) * (u₂ - 0.732)) *
      (0.15107 * (b - 8.09) + 0.0501) ≤ m ^ 2) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ m := by sorry

end Helfgott.V12Endpoint
