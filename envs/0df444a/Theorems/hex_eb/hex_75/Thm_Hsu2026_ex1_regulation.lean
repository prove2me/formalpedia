-- Prove2me | Theorems.hex_eb.hex_75.Thm_Hsu2026_ex1_regulation
-- name    : Hsu2026.ex1_regulation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:21:05.04247+00:00
-- url     : https://prove2.me/theorems/eb7597f7-dde0-5636-bce7-dfe6b40607aa
-- title:
--   Example 1: two-step regulation
-- statement:
--   For the three-zone kernel P(u) of (35): P(u) P(v) = 1 pi_d for all u, v; P(u) is stochastic for 0 <= u <= 1; T(mu) = pi_d + sqrt(mu_3) (mu_1 - mu_2) [1/4, 1/4, -1/2]; pi_d is invariant; and T^2(mu) = pi_d for every distribution mu.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 1, (35)-(38)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex1_regulation :
    (∀ u v : ℝ, ex1Mat u * ex1Mat v = fun _ j => ex1Target j) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsStochastic (ex1Mat u)) ∧
    (∀ μ, IsProbRow μ → chainMap ex1Chain μ =
      fun j => ex1Target j + Real.sqrt (μ 2) * (μ 0 - μ 1) * ![1 / 4, 1 / 4, -1 / 2] j) ∧
    chainMap ex1Chain ex1Target = ex1Target ∧
    ∀ μ, IsProbRow μ → (chainMap ex1Chain)^[2] μ = ex1Target := by sorry

end Hsu2026
