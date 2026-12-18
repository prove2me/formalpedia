-- Prove2me | Theorems.hex_fa.hex_12.Thm_ShortPathDequant_theorem_4_1
-- name    : ShortPathDequant.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:25.612044+00:00
-- url     : https://prove2.me/theorems/fa127501-53fa-553c-95e5-92b476f04675
-- title:
--   Main theorem for MAX-Ek-LIN2: time $2^{(1-\min\{\gamma,h(q_\eta)\})n+o(n)}$ given $H_{\min}$
-- statement:
--   Assume that the optimum value $H_{\min}$ is given. Fix $k\ge1$, $\eta\in(0,1)$ and $\gamma>0$. For every MAX-Ek-LIN2 instance, viewed as a homogeneous degree-$k$ objective $H$ on $\{-1,1\}^n$, with
--   $$|T_\eta|\le2^{(1-\gamma)n},\qquad T_\eta=\{x:H(x)\le(1-\eta)H_{\min}\},$$
--   an optimum assignment can be found with high probability in time $2^{(1-c)n+o(n)}$, where
--   $$c=\min\{\gamma,h(q_\eta)\},\qquad q_\eta=\frac{1-(1-\eta)^{1/k}}{2}.$$
--   Precisely, there is $f=o(n)$ depending only on $k,\eta,\gamma$ with the following property. For every $\delta\in(0,1)$, the algorithm (rejection-sample a uniform point $x$ of $T_\eta$, enumerate $B(x,r^{\mathrm{ns}}_\eta)$, stop at a point of value $H_{\min}$) outputs an optimum assignment within $2^{(1-c)n+f(n)}/\delta$ steps with probability at least $1-\delta$.
--
--   This is the classical counterpart of the short-path quantum algorithm for MAX-Ek-LIN2 under the low-energy-density condition.
--
--   Differences from the source:
--   - reading: an optimum assignment can be found with high probability in time 2^{(1−c)n+o(n)} → ∃ f = o(n) such that for every δ ∈ (0,1) the algorithm outputs an optimum within 2^{(1−c)n+f(n)}/δ steps with probability ≥ 1 − δ; reason: the proof converts expected time to bounded error by Markov's inequality; this covers every constant failure probability and every failure probability 2^{−o(n)}
--   - encoding: an optimum assignment can be found (there is an algorithm) → the explicit algorithm of the proof (rejection-sample T_η using H_min, enumerate B(x, r^ns_η), stop at value H_min) with its step count; reason: the proof's algorithm is the witness; one step per evaluation of H and per enumerated point, poly(n) time each
--   - encoding: a MAX-Ek-LIN2 instance → a homogeneous degree-k objective H (HomogPoly n k); reason: Section 4.1 identifies a MAX-Ek-LIN2 instance with its centered homogeneous objective
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 4.1, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 4.1** (Main theorem for MAX-Ek-LIN2), arXiv:2604.12131v1, p. 19 (PDF 21).

`H_min` is given. Fix `k ≥ 1`, `η ∈ (0, 1)` and `γ > 0`. There is `f = o(n)` (depending only on
`k, η, γ`) such that for every `n` and every homogeneous degree-`k` objective `H` on `{−1, 1}^n`
(the centered MAX-Ek-LIN2 objective) with `|T_η| ≤ 2^{(1−γ)n}`, and every `δ ∈ (0, 1)`, the
algorithm `linOutput`/`linSteps` (rejection-sample a uniform point of `T_η` using `H_min`,
enumerate `B(x, r^ns_η)`, stop at a point of value `H_min`) outputs an optimum assignment within
`2^{(1−c)n + f(n)}/δ` steps with probability at least `1 − δ`, where `c = min{γ, h(q_η)}`. -/
theorem theorem_4_1 (k : ℕ) (hk : 1 ≤ k) (η γ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hγ : 0 < γ) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (P : HomogPoly n k),
        ((thresholdSet P.eval η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (Z : ℕ → Ω → Cube n), IsUniformSource Pr Z →
          1 - δ ≤ Pr.real {ω |
            (∃ y, linOutput P η (fun j => Z j ω) = some y ∧ P.eval y = Hmin P.eval) ∧
            linSteps P η (fun j => Z j ω)
              ≤ ENNReal.ofReal (2 ^ ((1 - min γ (h (qEta k η))) * n + f n) / δ)} := by sorry

end ShortPathDequant
