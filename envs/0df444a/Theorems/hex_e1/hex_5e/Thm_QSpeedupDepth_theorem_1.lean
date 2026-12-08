-- Prove2me | Theorems.hex_e1.hex_5e.Thm_QSpeedupDepth_theorem_1
-- name    : QSpeedupDepth.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:47.000295+00:00
-- url     : https://prove2.me/theorems/e15e8840-9381-51ef-8d98-c607bb58d4c5
-- title:
--   Theorem 1 (p. 4): t-parallel d-round quantum algorithms are approximated by decision trees of depth 2^{O(d²)}(t log(1/δ)/ε)^{O(d)} (corrected: 1 + log(1/δ))
-- statement:
--   There is an absolute constant $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round quantum query algorithm $A$ on $x\in\{0,1\}^N$ (in particular every $t$-query $d$-round algorithm) with acceptance probability $f$, and all $\varepsilon>0$, $\delta\in(0,1]$, there is a classical decision tree $T$ with real leaf labels of depth
--   $$\operatorname{depth}(T)\le 2^{C d^2}\Big(\frac{t\,(1+\ln(1/\delta))}{\varepsilon}\Big)^{C d}$$
--   such that $\Pr_x\big[|T(x)-f(x)|\le\varepsilon\big]\ge 1-\delta$ for uniform $x$.
--
--   Differences from the source:
--   - generalization: t-query d-round algorithm (t queries in total) → t-parallel d-round algorithm (t queries per round); reason: every t-query d-round algorithm is t-parallel d-round with the same parameters (p. 7); the paper's proof covers the parallel model
--   - generalization: classical algorithm making T queries that approximates f within ε on a 1 − δ fraction → a deterministic decision tree with real leaf labels of depth ≤ the bound, |T(x) − f(x)| ≤ ε with probability ≥ 1 − δ over uniform x; reason: a deterministic tree is a classical algorithm making at most its depth many queries, so the Lean conclusion implies the source's; the paper's classical algorithm (Simulate, Figure 3) is such a tree
--   - correction: log(1/δ) inside the bound → 1 + ln(1/δ); reason: the proof goes through Theorem 9, whose printed form is false as δ → 1 (see Theorem 9); for δ ≤ 1/2 the two forms agree up to the absolute constants
--   - reading: 2^{O(d²)}, (·)^{O(d)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Theorem 1, p. 4

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Theorem 1** (arXiv:2608.19158v1, p. 4). Every `t`-parallel `d`-round quantum query algorithm
(in particular every `t`-query `d`-round one) has, for every `ε > 0` and `δ ∈ (0, 1]`, a classical
decision tree of depth `≤ 2^{C d²} · (t (1 + ln(1/δ))/ε)^{C d}` (`C` absolute) whose output is within
`ε` of the acceptance probability on a `1 − δ` fraction of inputs. -/
theorem theorem_1 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
      ∃ T : QMAvsQCMAH.DTree (Fin N) ℝ,
        (T.depth : ℝ) ≤ (2 : ℝ) ^ (C * (d : ℝ) ^ 2) * ((t : ℝ) * (1 + Real.log (1 / δ)) / ε) ^ (C * d) ∧
        1 - δ ≤ prX (fun x => |T.eval x - A.acc x| ≤ ε) := by sorry

end QSpeedupDepth
