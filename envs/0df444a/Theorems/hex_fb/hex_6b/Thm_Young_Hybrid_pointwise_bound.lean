-- Prove2me | Theorems.hex_fb.hex_6b.Thm_Young_Hybrid_pointwise_bound
-- name    : Young.Hybrid.pointwise_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.916506+00:00
-- url     : https://prove2.me/theorems/fb6b6a9a-4e84-5bd6-bbc3-60df9eb1fae4
-- title:
--   Pointwise bound for the Gaussian-smoothed family sum
-- statement:
--   For each $x$, the family sum of $|\sum _n c_n \chi \theta (n) e^{-a(x - log n)^2}|^2$ is at most $\sum _n |c_n|^2 (A w_n^2 + B e^{-a h^2} w_n)$, $w_n = e^{-a(x - log n)^2}$, with $A = 2(4(N(e^{2h} - 1) + 1) + 5Q^2k + 4)$ (terms with $|x - log n| \le  h$, an interval of length $\le  N(e^{2h} - 1) + 1$) and $B = 2(4N + 5Q^2k + 4)$ (the others).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L161-L259

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.pointwise_bound (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (x : ℝ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) ≤
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
        (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) * gw a x n ^ 2 +
          2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * Real.exp (-a * h ^ 2) * gw a x n) := by sorry
