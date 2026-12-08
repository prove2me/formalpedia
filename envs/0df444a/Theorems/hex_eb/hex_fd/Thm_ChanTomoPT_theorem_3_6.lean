-- Prove2me | Theorems.hex_eb.hex_fd.Thm_ChanTomoPT_theorem_3_6
-- name    : ChanTomoPT.theorem_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:34.148593+00:00
-- url     : https://prove2.me/theorems/ebfd12bf-6f4d-534f-b95e-b62cca122615
-- title:
--   Theorem 3.6 — estimating E(|0⟩⟨0|) with O(min{d1^{1.5}/ε, d1/ε²}) queries at τ = 1
-- statement:
--   Suppose $\tau=1$. There is a parallel tester making $O(\min\{d_1^{1.5}/\varepsilon,d_1/\varepsilon^2\})$ queries to $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ that outputs $\rho$ with $\|\rho-\mathcal E(|0\rangle\langle0|)\|_1\le\varepsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - reading: O(·) asymptotic notation → one existential constant C > 0 chosen before the dimensions and ε; reason: standard reading of O(·) as a uniform constant (standing assumption 7 of the brief)
--   - reading: range of ε not stated → ε ∈ (0, 1); reason: the range of Lemma 8.1 / the cited tomography algorithms the proof uses
--   - encoding: estimate ρ ∈ L(ℂ^{d2}), |0⟩ → estimates are d2 × d2 matrices; |0⟩ is the first basis vector of ℂ^{d1}; reason: Lean encoding
--   - encoding: a parallel tester producing an estimate → ParTomography: some parallel tester (Definition 2.10, arbitrary outcome type) whose outcomes are labelled by estimates; reason: Lean encoding of "an algorithm making parallel queries"
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.6, p. 21

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.6** (arXiv:2604.17369v2, Theorem 3.6, p. 21). Suppose `τ = r d2 / d1 = 1`. There is
a parallel tester making `O(min{d1^{1.5}/ε, d1/ε²})` queries to a channel `E ∈ QChan^r_{d1,d2}`
that produces an estimate `ρ` with `‖ρ − E(|0⟩⟨0|)‖₁ ≤ ε` with probability at least `2/3`.

One absolute constant `C`, chosen before `d1, d2, r, ε`; `ε ∈ (0, 1)`; the estimates are operators
`ρ ∈ L(ℂ^{d2})`; `|0⟩` is the first basis vector of `ℂ^{d1}`. -/
theorem theorem_3_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ d1 d2 r : ℕ, ∀ hd1 : 0 < d1, 0 < d2 → 0 < r → r * d2 = d1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ n : ℕ, (n : ℝ) ≤ C * min ((d1 : ℝ) ^ (3 / 2 : ℝ) / ε) (d1 / ε ^ 2) ∧
          ParTomography (QChan r d1 d2) (Est := Matrix (Fin d2) (Fin d2) ℂ) (fun _ => True)
            (fun ρ E => WildeQIT.traceNorm (ρ - E (Matrix.single ⟨0, hd1⟩ ⟨0, hd1⟩ 1))) ε n := by sorry

end ChanTomoPT
