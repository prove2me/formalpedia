-- Prove2me | Theorems.hex_f4.hex_17.Thm_StochKolmogorov_Extinct_hitting_to_grid_box
-- name    : StochKolmogorov.Extinct.hitting_to_grid_box
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T06:54:25.842986+00:00
-- url     : https://prove2.me/theorems/f4179520-b3f7-57b0-bb2a-694089dddaf9
-- title:
--   From hitting a compact set to a grid-time visit of a box (5.16)
-- statement:
--   Let $K\subset\mathbb{R}^{n,\circ}_+$ be compact, $T>0$, $\varepsilon,\lambda>0$, and suppose that from every $y\in K$ the process stays in the box $[\lambda,\lambda^{-1}]^n$ during $[0,T]$ with probability at least $1-\varepsilon$. Then for every interior $x$,
--   $$\mathbb{P}_x\{\exists t\ge0: X(t)\in K\}\ \le\ \mathbb{P}_x\{\exists k\in\mathbb{N}: X(kT)\in[\lambda,\lambda^{-1}]^n\}+\varepsilon.$$
--   Proof idea: apply the strong Markov property at the first hitting time $\tau$ of $K$; the window $[\tau,\tau+T]$ contains a grid time $kT$. This is the step leading to (5.16) of the source.
-- source:
--   Hening and Nguyen, Coexistence and extinction for stochastic Kolmogorov systems, Ann. Appl. Probab. 28 (2018); arXiv:1704.06984v1, Section 5, proof of Theorem 5.1, p. 24, (5.16)

import Mathlib
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace StochKolmogorov.Extinct

open EthierKurtz

theorem hitting_to_grid_box {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (K : Set (SDEState n)) (hK : IsCompact K) (hKo : K ⊆ openOrthant n)
    (T : ℝ≥0) (hT : 0 < T) (ε lam : ℝ) (hε : 0 < ε) (hlam : 0 < lam)
    (hstay : ∀ y ∈ K, 1 - ENNReal.ofReal ε ≤
      P {ω | ∀ t : ℝ≥0, t ≤ T → ∀ i, lam ≤ X y t ω i ∧ X y t ω i ≤ lam⁻¹}) :
    ∀ x ∈ openOrthant n,
      P {ω | ∃ t : ℝ≥0, X x t ω ∈ K} ≤
        P {ω | ∃ k : ℕ, ∀ i, lam ≤ X x ((k : ℝ≥0) * T) ω i ∧
          X x ((k : ℝ≥0) * T) ω i ≤ lam⁻¹} + ENNReal.ofReal ε := by sorry

end StochKolmogorov.Extinct
