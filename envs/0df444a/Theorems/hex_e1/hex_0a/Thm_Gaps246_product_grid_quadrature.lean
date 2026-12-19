-- Prove2me | Theorems.hex_e1.hex_0a.Thm_Gaps246_product_grid_quadrature
-- name    : Gaps246.product_grid_quadrature
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:22:59.066291+00:00
-- url     : https://prove2.me/theorems/e10a1f97-c5b1-5c2b-aada-2d234bf94844
-- title:
--   Product quadrature from convergence of one-dimensional cumulative masses
-- statement:
--   For ordered nodes in $[0,c]$ with nonnegative weights whose cumulative masses tend to $x$ for every $x$ in this interval, the product quadrature converges to the cube integral. The integrands may vary with the grid if they are uniformly bounded and converge along every sequence approaching almost every point of the cube.
-- source:
--   Direct cell decomposition and dominated convergence for the Prove2Me bounded gaps 246 campaign.

import Mathlib
open Finset Filter MeasureTheory
open scoped Topology

theorem Gaps246.product_grid_quadrature {k : ℕ} (T : ℕ → Finset ℕ) (a t : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ht : ∀ᶠ N in atTop, (∀ n ∈ T N, 0 ≤ a N n ∧ t N n ∈ Set.Icc 0 c) ∧
      ∀ i ∈ T N, ∀ j ∈ T N, i ≤ j → t N i ≤ t N j)
    (hcdf : ∀ z ∈ Set.Icc 0 c, Tendsto (fun N => ∑ n ∈ T N with t N n ≤ z, a N n) atTop (𝓝 z))
    (f : ℕ → (Fin k → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᶠ N in atTop, ∀ x ∈ (Set.Icc (0 : Fin k → ℝ) (fun _ => c)), |f N x| ≤ M)
    (hg : ∀ᵐ x : Fin k → ℝ, x ∈ (Set.Icc (0 : Fin k → ℝ) (fun _ => c)) →
      ∀ y : ℕ → Fin k → ℝ, Tendsto y atTop (𝓝 x) → Tendsto (fun N => f N (y N)) atTop (𝓝 (g x))) :
    Tendsto (fun N => ∑ r ∈ Fintype.piFinset (fun _ : Fin k => T N),
      f N (fun i => t N (r i)) * ∏ i, a N (r i)) atTop (𝓝 (∫ x in (Set.Icc (0 : Fin k → ℝ) (fun _ => c)), g x)) := by sorry
