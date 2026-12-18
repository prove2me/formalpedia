-- Prove2me | Theorems.hex_f7.hex_e1.Thm_NoLowDegTest_proposition_3_24
-- name    : NoLowDegTest.proposition_3_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:50.412103+00:00
-- url     : https://prove2.me/theorems/f7e1968a-3680-5b61-9c13-e76312e8e4a7
-- title:
--   Proposition 3.24 — $\|\rho_0-\rho_1\|_1\le(q+2)q^{t-m}$
-- statement:
--   Let $q$ be prime, $m\ge1$ and $t\in\mathbb N$. Then $\|\rho_0-\rho_1\|_1\le(q+2)\cdot q^{t-m}$.
--
--   Differences from the source:
--   - encoding: m unrestricted (ρ1 samples v ≠ 0^m) → m ≥ 1; reason: ρ1 is defined only for m ≥ 1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Proposition 3.24, p. 20

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Proposition 3.24, arXiv:2608.00265v1, p. 20: `‖ρ0 − ρ1‖₁ ≤ (q + 2)·q^{t−m}`. -/
theorem proposition_3_24 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (rho0 m q t - rho1 m q t) ≤ ((q : ℝ) + 2) * (q : ℝ) ^ ((t : ℤ) - m) := by sorry

end NoLowDegTest
