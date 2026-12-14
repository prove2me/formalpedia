-- Prove2me | Theorems.hex_e2.hex_10.Thm_TernaryGoldbach_MinorArcs_typeII_638_book_probe_clean
-- name    : TernaryGoldbach.MinorArcs.typeII_638_book_probe_clean
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T04:03:56.841016+00:00
-- url     : https://prove2.me/theorems/e21060d7-8014-54c3-83bd-9670a6503cf0
-- title:
--   Type II book clean-preamble replica
-- statement:
--   Clean-preamble replica of typeII_638_book using the axiom-free public TG27C3Pub chain.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_638_book_probe_clean {α x Q θ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hθ : rexp 1 ≤ θ)
    (hVA : (V : ℝ) ≤ 2 * θ * q) (hAU : 2 * θ * q ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * x * √(1 / 4 / (2 * Nat.totient q)) * √((Real.log (x / (U * (2 * θ * q))) +
        Real.log (2 * q) * (Real.log (Real.log (x / U / (2 * q))) -
          Real.log (Real.log (2 * θ * q / (2 * q))))) *
        (0.15107 * Real.log (x / (U * (2 * θ * q))) + 0.0231 + 2 * zeta3 * √(x / (2 * θ * q)) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) * (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      4 * (√(kap1 x U V) * (√(x ^ 2 / (16 * q) + q * x) * (2 / 3 *
        (Real.log (2 * θ * q) * √(Real.log (2 * θ * q)) - Real.log V * √(Real.log V))) +
        x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (2 * θ * q)) * √(2 * θ * q))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
