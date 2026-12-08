-- Prove2me | Theorems.hex_de.hex_11.Thm_DenserPlanarSC_lemma_9
-- name    : DenserPlanarSC.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:01.531384+00:00
-- url     : https://prove2.me/theorems/de11115f-aa63-5aef-8aea-df41c0ee86cb
-- title:
--   Lemma 9 — quantum-classical comparison $|x\rangle|z\rangle\mapsto|x\rangle|z\oplus(x<c)\rangle$: all four resource columns
-- statement:
--   There is one absolute constant $K$ such that for every $n$ and every classical $c$ with $1\le c<2^n$, the comparator $|x\rangle|z\rangle\mapsto|x\rangle|z\oplus(x<c)\rangle$ (correct on every $x\in[0,2^n)$, $z\in\{0,1\}$) is computed by reversible circuits with (clean ancillae, dirty ancillae, Toffoli count)
--
--   | Minimum Toffoli [66] | Few ancilla [66] | Fewer ancilla (new) | Minimum ancilla (new) |
--   |---|---|---|---|
--   | $(n-1,\ 0,\ \le n-1)$ | $(\log_2^*n,\ 0,\ \le3n)$ | $(3,\ 0,\ 8n\pm K)$ | $(0,\ 1,\ \le16n(\log_2n-2)+K)$ |
--
--   in the circuit model of Lemma 8.
--
--   Differences from the source:
--   - generalization: $x$ a non-zero $n$-bit integer → every $x\in[0,2^n)$ (and both $z\in\{0,1\}$); reason: the circuits must be correct on every register value; $x\ne0$ is the special case
--   - reading: "a quantum circuit ... using the following resources" → a reversible circuit over NOT, CNOT, Toffoli and measurement-based AND uncomputation with exactly the listed ancilla wires, correct for every dirty-ancilla value; reason: the gate set of the paper's construction via Lemma 8 and of [66]; idle wires make the counts upper bounds
--   - reading: exact Toffoli entries $n-1$, $3n$ → at most $n-1$, at most $3n$; reason: resource tables state budgets
--   - reading: $8n\pm O(1)$, $16n(\log_2n-2)+O(1)$ → $|t-8n|\le K$, $t\le16n(\log_2n-2)+K$, one constant $K$ chosen before $n$ and $c$; reason: $O(1)$ is independent of $n$ and the classical $c$
--   - encoding: $\log^*_2 n$ clean ancillae; $n-1$ at small $n$ → least $k$ with $\log_2^{(k)}n\le1$; natural-number subtraction; reason: standard iterated logarithm; $n-1=0$ at $n=0$ is vacuous since $c\ge1$ forces $n\ge1$
--   - encoding: registers $|x\rangle|z\rangle$ → little-endian $x$ on wires $0..n-1$, $z$ on wire $n$; reason: a fixed wire order changes no instance
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 9 and its proof, p. 89

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

/-- **Lemma 9** (Quantum-classical comparison), arXiv:2605.30455v1, p. 89 (all four columns).

There is one absolute constant `K` such that for every `n` and every non-zero `n`-bit classical
`c` (`1 ≤ c < 2^n`), the comparator `|x⟩|z⟩ ↦ |x⟩|z ⊕ (x < c)⟩` (correct on every
`x ∈ [0, 2^n)` and `z ∈ {0, 1}`) has circuits with (clean ancillae, dirty ancillae, Toffoli
gates) `(n−1, 0, ≤ n−1)`, `(log*₂ n, 0, ≤ 3n)`, `(3, 0, 8n ± K)` and
`(0, 1, ≤ 16n(log₂n − 2) + K)`. -/
theorem lemma_9 :
    ∃ K : ℝ, ∀ n c : ℕ, 1 ≤ c → c < 2 ^ n →
      Realizable (n + 1) (n - 1) 0 (fun _ => True) (compareMap n c) (fun t => t ≤ n - 1) ∧
      Realizable (n + 1) (logStar n) 0 (fun _ => True) (compareMap n c) (fun t => t ≤ 3 * n) ∧
      Realizable (n + 1) 3 0 (fun _ => True) (compareMap n c)
        (fun t => |(t : ℝ) - 8 * n| ≤ K) ∧
      Realizable (n + 1) 0 1 (fun _ => True) (compareMap n c)
        (fun t => (t : ℝ) ≤ 16 * n * (Real.logb 2 n - 2) + K) := by sorry

end DenserPlanarSC
