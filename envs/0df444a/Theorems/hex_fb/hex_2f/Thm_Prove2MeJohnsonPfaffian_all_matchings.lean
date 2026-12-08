-- Prove2me | Theorems.hex_fb.hex_2f.Thm_Prove2MeJohnsonPfaffian_all_matchings
-- name    : Prove2MeJohnsonPfaffian.all_matchings
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:44:03.58557+00:00
-- url     : https://prove2.me/theorems/fb2f9db7-1c75-5848-84d0-59f62838f8e1
-- title:
--   A Pfaffian lower bound for every perfect matching
-- statement:
--   Given strictly increasing real nodes and a positive, nonincreasing, log-convex function on positive reals, the Pfaffian of the skew-symmetric difference-kernel matrix is at least the product of the upper-triangular entries along any perfect matching. [Original source](https://arxiv.org/pdf/2610.24371v1#page=14) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/johnson-pfaffian/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/johnson-pfaffian/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/JohnsonPfaffian.lean)
-- source:
--   William Johnson, Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds, Conjecture 7.1, https://arxiv.org/pdf/2610.24371v1#page=14

import Definitions.hex_f9.hex_41.Def_Prove2MeJohnsonPfaffian

open Prove2MeJohnsonPfaffian

open scoped BigOperators

theorem Prove2MeJohnsonPfaffian.all_matchings (m : ℕ) (hm : 0 < m) (x : Fin (2*m) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hpos : ∀ t > 0, 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    (a b : Fin m → Fin (2*m)) (hpartition : Function.Bijective (Sum.elim a b))
    (hab : ∀ i, a i < b i) :
    (∏ i, f (x (b i) - x (a i))) ≤ pfaffian (kernel x f) := by sorry
