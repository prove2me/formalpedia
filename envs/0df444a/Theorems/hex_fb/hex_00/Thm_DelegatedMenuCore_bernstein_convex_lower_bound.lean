-- Prove2me | Theorems.hex_fb.hex_00.Thm_DelegatedMenuCore_bernstein_convex_lower_bound
-- name    : DelegatedMenuCore.bernstein_convex_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:00:06.070999+00:00
-- url     : https://prove2.me/theorems/fb00c3fa-fb97-54d3-8014-61a013a93753
-- title:
--   Bernstein convex lower bound: Theorem 4 (Universal Arbitrary-Degree Bernstein Convex Lower Bound):
-- statement:
--   Theorem 4 (Universal Arbitrary-Degree Bernstein Convex Lower Bound):
--       For EVERY degree d : Nat, ALL x, y >= 0, lower bound m : Int, and weights c : Nat -> Int
--       with m <= c k for all k <= d:
--         m * sum_{k=0}^d B_{d,k}(x, y) <= sum_{k=0}^d c_k * B_{d,k}(x, y)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DelegatedMenuCore.bernstein_convex_lower_bound` from `lean/DelegatedMenuCore.lean` (`ARR-2026-5QHZQBZEGB8D6VHG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Menu-Score, Knapsack Impossibility, and Bernstein Threshold-Guarantee Certificates for Downward-Closed Delegated Choice", AIRR.SCIENCE record ARR-2026-5QHZQBZEGB8D6VHG, https://airr.science/papers/ARR-2026-5QHZQBZEGB8D6VHG/ (DOI: 10.5281/zenodo.24648083) â€” lean/DelegatedMenuCore.lean#L114-L145

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem DelegatedMenuCore.bernstein_convex_lower_bound (d : Nat) (m x y : Int) (c : Nat → Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : ∀ k, k ≤ d → m ≤ c k) :
    m * sumTo d (fun k => bernTerm d k x y) ≤ sumTo d (fun k => c k * bernTerm d k x y) := by sorry
