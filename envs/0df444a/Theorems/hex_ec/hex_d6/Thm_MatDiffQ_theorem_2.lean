-- Prove2me | Theorems.hex_ec.hex_d6.Thm_MatDiffQ_theorem_2
-- name    : MatDiffQ.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:48.630176+00:00
-- url     : https://prove2.me/theorems/ecd6dda9-7b32-50f6-b10d-18f8139ae0ee
-- title:
--   Theorem 2 — query lower bound Ω((Lt/ϵ)|log(1−p)|) for diagonal A ⪯ 0, C = 1, B = D = 0
-- statement:
--   There is a universal constant $c_0>0$ such that for all $n$, $\mathrm{nanc}\ge1$, $t\ge6$, $0<\epsilon\le t/100$ and $p\in(3/4,1)$: let an oracle circuit (chosen from $n,\mathrm{nanc},t,\epsilon,p$) with access to one oracle $U$ on $n+\mathrm{nanc}$ qubits output, for every diagonal $A\preceq0$ on $n$ qubits and every exact block-encoding $U$ of $A$ (constant $a=1$), an estimate $z$ with $|z-\langle0|X(t)|0\rangle|\le\epsilon$ with probability at least $p$, where $X(t)=\int_0^tds\,e^{(t-s)A^\dagger}$ is the solution (2) with $C=1$, $B=D=0$. Then for every diagonal $A\preceq0$ with $\|A\|\le1$ the circuit makes at least $c_0\,\tfrac{Lt}{\epsilon}|\log(1-p)|$ uses of $U$ (forward, inverse or controlled), where $L=\int_0^tds\,e^{2s\xi_A}$ and $\xi_A$ is the log-norm of $A$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: 'requires Ω((Lt/ϵ)|log(1−p)|) uses' with an instance-dependent L → every circuit correct on the whole class makes at least c₀(L(A)t/ϵ)|log(1−p)| queries, for every A in the class; reason: R14: the query count of a circuit does not depend on the instance; the class contains A = 0, so this is the paper's bound
--   - encoding: block-encoding access to A with a = 1 (ancilla count unstated) → nanc ≥ 1 ancilla qubits; reason: the proof's LCU (E33) needs one ancilla; with nanc = 0 only unitary A have exact block-encodings and the class degenerates
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: A ⪯ 0 → (−A) positive semidefinite (`Matrix.PosSemidef`); reason: Mathlib's Loewner order
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 2, p. 5

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix ComplexOrder

namespace MatDiffQ

/-- **Theorem 2** (Query lower bound; arXiv:2605.16195v1, p. 5). There is a universal constant
`c₀ > 0` such that: let `A ⪯ 0` be diagonal, `C = 1`, `D = B = 0`, and assume block-encoding
access to `A` (with constant `a = 1`, `nanc ≥ 1` ancilla qubits). Let `t ≥ 6` and `ϵ > 0` with
`ϵ ≤ t/100`. Then every quantum algorithm (an oracle circuit chosen from `n, nanc, t, ϵ, p`) that
computes `⟨0|X(t)|0⟩` within error `ϵ` with success probability at least `p ∈ (3/4, 1)` for every
such `A` and every block-encoding of it requires at least `c₀ (Lt/ϵ) |log(1 − p)|` uses of the
block-encoding and its inverse (controlled uses included), where `L = ∫₀ᵗ ds e^{2sξ_A}` and
`ξ_A` is the log-norm of `A`, for every such `A`. Here `X(t) = ∫₀ᵗ ds e^{(t−s)A†}` is the
solution (2) with `C = 1`, `B = D = 0`. -/
theorem theorem_2 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n nanc : ℕ) (t ε p : ℝ), 1 ≤ nanc → 6 ≤ t → 0 < ε → ε ≤ t / 100 →
        3 / 4 < p → p < 1 →
        ∀ circ : OracleCircuit Unit (fun _ => n + nanc) ℂ,
          (∀ A : Op n, A.IsDiag → (-A).PosSemidef →
            ∀ U : Op (n + nanc), IsBlockEncoding 1 0 U A →
              p ≤ circ.prob (fun _ => U) (fun z =>
                ‖z - braket (ket0 n) (solX A 0 1 0 t) (ket0 n)‖ ≤ ε)) →
          ∀ A : Op n, A.IsDiag → (-A).PosSemidef → specNorm A ≤ 1 →
            c₀ * (intExp2 (logNorm A) t * t / ε) * |Real.log (1 - p)| ≤
              queries circ.gates () := by sorry

end MatDiffQ
