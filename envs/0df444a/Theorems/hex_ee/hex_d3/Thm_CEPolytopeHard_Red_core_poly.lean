-- Prove2me | Theorems.hex_ee.hex_d3.Thm_CEPolytopeHard_Red_core_poly
-- name    : CEPolytopeHard.Red.core_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:29.341048+00:00
-- url     : https://prove2.me/theorems/eed31775-a1de-5d22-bc81-f35f8af4d5f9
-- title:
--   Theorem 4(ii), reduction: circuits with a $(1-\gamma)$ fraction of gates reduce to $N^{-c}$-correlated equilibria
-- statement:
--   For rational $0<\tau<1/4$ and $0<\gamma<1$ there is a number of players $n_0$ such that for every real $C\ge1$ there is $c>0$ with a polynomial-time search reduction from
--   - satisfying at least $(1-\gamma)d$ gates of a fan-out-two generalized circuit with $d$ nodes at tolerance $\tau$,
--
--   to
--   - computing an $N^{-c}$-correlated equilibrium supported on at most $N^C$ profiles in an $n_0$-player multilinear polytope game of encoding length $N$.
--
--   Composed with Assumption 2.2, this gives Theorem 4(ii).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), Section 4.2, p.25 (proof of Theorem 4(ii))

import Mathlib
import Definitions.hex_a9.hex_f9.Def_CEPolytopeHard_gcircuitProblem
import Definitions.hex_4b.hex_62.Def_CEPolytopeHard_ceProblem
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Proof of Theorem 4(ii), the reduction** (Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang,
*The Complexity of Correlated Equilibria Beyond Normal-Form Games*, arXiv:2605.17665, Section 4.2,
p.25: "We follow the same construction … choose a parameter δ such that δ² ≤ γτ²/64 … b is
constant, r = O(log n), and ζ = n^{−O(1)} … ϵ = Θ(ζ⁶) = n^{−O(1)}").
For rational `0 < τ < 1/4` and `0 < γ < 1` there is `n₀` such that for every `C ≥ 1` some `c > 0`
gives a polynomial-time search reduction from satisfying a `(1 − γ)` fraction of the gates of a
fan-out-two generalized circuit at tolerance `τ` to computing an `N^{−c}`-correlated equilibrium
with at most `N^C` support profiles in an `n₀`-player multilinear polytope game. -/
theorem core_poly (τ γ : ℚ) (h0 : 0 < τ) (h1 : τ < 1 / 4) (g0 : 0 < γ) (g1 : γ < 1) :
    ∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧
      CardinalMatching.SearchReduces (gcircuitProblem (τ : ℝ) (γ : ℝ))
        (ceProblem n₀ C (fun N => (N : ℝ) ^ (-c))) := by sorry

end CEPolytopeHard.Red
