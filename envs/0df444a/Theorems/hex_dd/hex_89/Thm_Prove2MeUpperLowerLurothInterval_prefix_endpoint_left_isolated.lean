-- Prove2me | Theorems.hex_dd.hex_89.Thm_Prove2MeUpperLowerLurothInterval_prefix_endpoint_left_isolated
-- name    : Prove2MeUpperLowerLurothInterval.prefix_endpoint_left_isolated
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:56:17.145123+00:00
-- url     : https://prove2.me/theorems/dd8930bb-2c57-5894-881f-a81d8f04b043
-- title:
--   Finite-prefix endpoints are isolated from the left in closure (lowerDigitSet k)
-- statement:
--   For $k \ge 3$ and any finite word $w$ of digits $\ge k$, the endpoint $f_w(0)$ is isolated from the left within $\overline{\mathrm{lowerDigitSet}(k)}$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 3, Fact 1)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.prefix_endpoint_left_isolated (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) : ∃ δ > 0, ∀ y ∈ closure (lowerDigitSet k), lurothWord w 0 - δ < y → lurothWord w 0 ≤ y := by sorry
