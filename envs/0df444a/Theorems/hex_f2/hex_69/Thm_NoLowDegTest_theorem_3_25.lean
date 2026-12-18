-- Prove2me | Theorems.hex_f2.hex_69.Thm_NoLowDegTest_theorem_3_25
-- name    : NoLowDegTest.theorem_3_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:54.776122+00:00
-- url     : https://prove2.me/theorems/f2691193-22aa-5ae4-8a4b-ad777a5bd555
-- title:
--   Theorem 3.25 — degree-2 phase states need at least $m-2$ copies
-- statement:
--   Let $q$ be prime, $m\in\mathbb N$ and $\varepsilon\in(0,1-1/q]$. Every $\varepsilon$-tester for $m$-variate degree-2 phase states over $\mathbb F_q$ (the set $P_{\mathrm{RM}_q[m,2]}$) uses at least $m-2$ copies.
--
--   Differences from the source:
--   - reading: "m-variate degree-2 phase states" → P_{RM_q[m,2]}: |ψ_f⟩ for every f of degree ≤ 2, constant and linear terms included; reason: Section 3.4 drops the constant term only because it is a global phase; RM_q[m,2] is the set of degree-2 polynomials (over F_2, x_i² = x_i)
--   - reading: proof's closing "since q^{t−m} → 0 as n → ∞ unless …" (garbled) → every m, no "sufficiently large" threshold; reason: the inequality 1/3 ≤ (q+2)/2 · q^{t−m} derived in the proof forces t ≥ m − 2 for every prime q and m (q = 2: q^{m−t} ≤ 6 < 8; q ≥ 3: q^{m−t} ≤ 3(q+2)/2 < q²)
--   - encoding: "every ε-tester requires at least T copies" → for every k and every M with IsTester (P) ε k M, T ≤ k; reason: Definition 2.1 with the infidelity distance; a tester is the accepting operator 0 ≤ M ≤ I of the two-outcome measurement
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.25, p. 21

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Theorem 3.25, arXiv:2608.00265v1, p. 21: any `ε`-tester for `m`-variate degree-2 phase states
requires at least `m − 2` copies for `ε ∈ (0, 1 − 1/q]`. -/
theorem theorem_3_25 (q : ℕ) [Fact q.Prime] (m : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 - 1 / (q : ℝ)) :
    ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
      IsTester (PC (RM q m 2)) ε k M → (m : ℤ) - 2 ≤ k := by sorry

end NoLowDegTest
