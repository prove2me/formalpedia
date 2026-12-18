-- Prove2me | Theorems.hex_f9.hex_e5.Thm_NestedCollisionTS_theorem_6_4
-- name    : NestedCollisionTS.theorem_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:39.334021+00:00
-- url     : https://prove2.me/theorems/f9e56bce-7332-56cb-8d8a-3dfec6b53c44
-- title:
--   Theorem 6.4 — a classical algorithm with Θ(N^{1/ℓ} N₀^{1/(2ℓ)}) queries solves ℓ-Nested Collision Finding (corrected: M a sufficiently large polynomial of N)
-- statement:
--   **Theorem 6.4** (arXiv:2602.23763v3, p. 27). For every $\ell\ge1$ there is a classical algorithm that uses $\Theta(N^{1/\ell}N_0^{1/(2\ell)})$ queries and solves $\ell$-Nested Collision Finding with constant probability, provided $N_0=O(N^{2/(\ell-1)})$. For $\ell=1$ the only constraint is that $N_0$ is a polynomial of $N$.
--
--   Lean: $\ell\ge1$ and $c_0>0$ are given. Then there are $p>0$, $C\ge1$, an exponent $a$ and $N_*$ such that for every $N\ge N_*$, every $N_0\ge1$ in range, every $M\ge N^a$ and every target distribution, some classical algorithm with unbounded memory makes between $X/C$ and $CX$ queries, where $X=N^{1/\ell}N_0^{1/(2\ell)}$, and succeeds with probability at least $p$.
--
--   Differences from the source:
--   - correction: no lower bound on M (Definition 6.1: M a polynomial of N) → M ≥ N^a for an existential exponent a ("M a sufficiently large polynomial of N"); reason: without it the claim is false: for M = ℓ there is a single valid tuple and no pair of different valid tuples, so no algorithm succeeds; the algorithm of the proof queries Θ(K^{1/ℓ}N^{1/ℓ}) distinct points of [M]
--   - encoding: "uses Θ(X) queries", "constant probability" → ∃ p > 0, C ≥ 1: for every target the query count lies in [X/C, C·X] and the success probability is ≥ p; reason: Θ is both an upper and a lower bound on the query count (BRIEF pitfall); asymptotic convention
--   - reading: N₀ = O(N^{2/(ℓ-1)}) for ℓ ≥ 1 → N₀ ≤ c₀ N^{2/(ℓ-1)} for ℓ ≥ 2; N₀ ≤ N^{c₀} for ℓ = 1; reason: 2/(ℓ-1) is undefined at ℓ = 1; Definition 6.1 then only asks N₀ to be a polynomial of N (BRIEF pitfall)
--   - encoding: a classical algorithm (memory unrestricted) → a CAlg with an arbitrary finite state set; reason: any algorithm with finitely many queries has finitely many histories
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 6.4, p. 27

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 6.4** (arXiv:2602.23763v3, p. 27). For any `ℓ ≥ 1`, there exists a classical
algorithm that uses `Θ(N^{1/ℓ} N₀^{1/(2ℓ)})` queries to solve the `ℓ`-Nested Collision Finding
Problem with constant probability if `N₀ = O(N^{2/(ℓ-1)})`.

Reading: for `ℓ ≥ 2` the hypothesis is `N₀ ≤ c₀ N^{2/(ℓ-1)}`; for `ℓ = 1` the exponent `2/(ℓ-1)` is
undefined and the only constraint is that of Definition 6.1 (`N₀` a polynomial of `N`:
`N₀ ≤ N^{c₀}`). There are `p > 0`, `C ≥ 1`, an exponent `a` and `N_*` such that for every
`N ≥ N_*`, `1 ≤ N₀` in range, `M ≥ N^a` and every target distribution a classical algorithm
(memory unrestricted) makes between `X/C` and `C X` queries, `X = N^{1/ℓ} N₀^{1/(2ℓ)}`, and succeeds
with probability at least `p`. The lower bound `M ≥ N^a` is added (as in Theorem 6.5). -/
theorem theorem_6_4 (l : ℕ) (hl : 1 ≤ l) (c0 : ℝ) (hc0 : 0 < c0) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (N N0 M : ℕ) [NeZero N],
      Nstar ≤ N → (N : ℝ) ^ a ≤ M → 1 ≤ N0 →
      (if l = 1 then (N0 : ℝ) ≤ (N : ℝ) ^ c0
        else (N0 : ℝ) ≤ c0 * (N : ℝ) ^ ((2 : ℝ) / ((l : ℝ) - 1))) →
      ∀ D : Fin N → ℝ, IsDistribution D →
      ∃ A : CAlg M N l N0,
        A.QueriesBetween (C⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / l) * (N0 : ℝ) ^ ((1 : ℝ) / (2 * l))))
          (C * ((N : ℝ) ^ ((1 : ℝ) / l) * (N0 : ℝ) ^ ((1 : ℝ) / (2 * l)))) ∧
        p ≤ A.success D := by sorry

end NestedCollisionTS
