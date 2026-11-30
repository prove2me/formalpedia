-- Prove2me | Theorems.hex_f5.hex_80.Thm_EthierKurtz_ItoV_exists_riemann_stieltjes
-- name    : EthierKurtz.ItoV.exists_riemann_stieltjes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:27.226194+00:00
-- url     : https://prove2.me/theorems/f580da7c-1513-5a86-aaee-b3658ace3ea0
-- title:
--   Riemann–Stieltjes integral against a continuous path of bounded variation
-- statement:
--   Let $g,v:[0,\infty)\to\mathbb R$ be continuous functions, and suppose that $v$ has bounded variation on every interval $[0,T]$. Then there is a continuous function $K:[0,\infty)\to\mathbb R$ such that for every $t\ge 0$ the left Riemann–Stieltjes sums along the dyadic partitions of $[0,t]$ converge:
--
--   $$
--   \sum_{k=0}^{2^n-1} g\Big(\frac{kt}{2^n}\Big)\Big(v\Big(\frac{(k+1)t}{2^n}\Big)-v\Big(\frac{kt}{2^n}\Big)\Big)\ \xrightarrow[n\to\infty]{}\ K(t)=\int_0^t g\,dv .
--   $$
--
--   This is the classical Riemann–Stieltjes integral of a continuous integrand against a continuous integrator of bounded variation, together with the continuity of $t\mapsto\int_0^t g\,dv$. It provides, path by path, the finite-variation integrals and the bracket integrals in the change of variables formula.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5) (pathwise integrals against finite-variation processes); classical Riemann–Stieltjes theory, e.g. Rudin, Principles of Mathematical Analysis, 3rd ed., Ch. 6 (Theorem 6.8).

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.exists_riemann_stieltjes (g v : ℝ≥0 → ℝ) (hg : Continuous g)
    (hv : Continuous v) (hbv : ∀ T : ℝ≥0, BoundedVariationOn v (Set.Icc 0 T)) :
    ∃ K : ℝ≥0 → ℝ, Continuous K ∧ ∀ t : ℝ≥0, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
      g ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) *
        (v (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) - v ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0))))
      atTop (𝓝 (K t)) := by sorry
