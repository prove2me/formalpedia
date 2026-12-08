-- Prove2me | Theorems.hex_dc.hex_3f.Thm_QChanStein_proposition_A_1
-- name    : QChanStein.proposition_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:12.567665+00:00
-- url     : https://prove2.me/theorems/dc3ffd1c-6551-52fb-8449-69174259c48c
-- title:
--   Proposition A.1 — polynomial parallelization: a general tester with pair $(a,b)$ gives a parallel one with $(a/g_n,b/g_n)$; (A.1)
-- statement:
--   **Proposition A.1 (Polynomial parallelization).** Let $\mathcal N,\mathcal M:A\to B$ be CPTP and $n\ge1$. Every $n$-slot general tester with acceptance pair $(a,b)$ admits an $n$-slot parallel tester with pair $(a/g_n,b/g_n)$. Consequently, for $0\le\varepsilon<1$,
--   $$\beta^{\mathrm{gen}}_\varepsilon(\mathcal N^{\otimes n},\mathcal M^{\otimes n})\ge g_n\,\beta^{\mathrm{par}}_{1-(1-\varepsilon)/g_n}(\mathcal N^{\otimes n},\mathcal M^{\otimes n})\qquad(\mathrm{A}.1).$$
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: β^S_ε ∈ [0, 1] → beta in [0, ∞] (ENNReal), g_n cast to ENNReal; reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: ε in (A.1) → hypotheses 0 ≤ ε < 1; reason: the domain of Definitions 2.1-2.3
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, Proposition A.1, p. 18

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Proposition A.1 (Polynomial parallelization), arXiv:2609.30268v1, p. 18. Every `n`-slot
general tester with acceptance pair `(a, b)` admits an `n`-slot parallel tester with pair
`(a/g_n, b/g_n)`. Consequently `β^gen_ε(N^{⊗n}, M^{⊗n}) ≥ g_n β^par_{1−(1−ε)/g_n}(N^{⊗n}, M^{⊗n})`
(A.1) for `0 ≤ ε < 1`. -/
theorem proposition_A_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ T ∈ genTesters a b n, ∃ T' ∈ parTesters a b n,
      accProb N n T'.1 = accProb N n T.1 / gFactor a b n ∧
      accProb M n T'.1 = accProb M n T.1 / gFactor a b n) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (gFactor a b n : ENNReal) * beta .par (1 - (1 - ε) / gFactor a b n) n N M ≤
        beta .gen ε n N M := by sorry

end QChanStein
