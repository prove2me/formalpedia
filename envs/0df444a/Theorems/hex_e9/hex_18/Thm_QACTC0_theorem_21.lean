-- Prove2me | Theorems.hex_e9.hex_18.Thm_QACTC0_theorem_21
-- name    : QACTC0.theorem_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:54.198506+00:00
-- url     : https://prove2.me/theorems/e9182281-e1da-5587-a2a1-48338fb339cf
-- title:
--   Theorem 21 — $\mathsf{TC}^0$ in constant-depth polynomial-size QAC from $\mathrm{poly}(n)$ copies of the input, error $2^{-\mathrm{poly}(n)}$
-- statement:
--   **Theorem 21.** Let $f=(f_n)$ be exactly computed by constant-depth polynomial-size classical circuits of symmetric gates. Then for every exponent $c$ there are a depth $D$, a constant $K$ and copy numbers $1\le m(n)\le K(n+1)^K$ such that for every $n$ some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits, on input $|x,x,\dots,x\rangle$ ($m(n)$ copies of $x\in\{0,1\}^n$) with $|0\rangle$ ancillas, outputs $f_n(x)$ with probability at least $1-2^{-n^c}$.
--
--   Differences from the source:
--   - encoding: a Boolean function $f:\{0,1\}^n\to\{0,1\}$ in a constant-depth polynomial-size statement → a family `f : (n : ℕ) → (Fin n → Bool) → Bool`, constants chosen before $n$; reason: standing assumption of the paper (pp. 8–10); same instances
--   - encoding: a constant-depth polynomial-size classical circuit of symmetric gates → `InSymCircuits`: acyclic gate lists with unbounded fanin and fanout, every gate a symmetric Boolean function of its wires (constant gates of arity $0$ included), depth at most $d$ and at most $K(n+1)^K$ gates; reason: the paper's circuit model (pp. 8–9); a constant is a symmetric function of zero inputs
--   - reading: error $2^{-\mathrm{poly}(n)}$ → for every prescribed exponent $c$, error at most $2^{-n^c}$; reason: strong reading of $2^{-\mathrm{poly}(n)}$; the proof provides it by taking $r=\mathrm{poly}(n)$ in Theorem 20
--   - encoding: $m=\mathrm{poly}(n)$ copies → a copy number $m(n)$ fixed per input length with $1\le m(n)\le K(n+1)^K$; reason: polynomially bounded and independent of $x$
--   - encoding: given $m$ identical copies $|x,x,\dots,x\rangle$ → input $(j,i)\mapsto x_i$ on `Fin m × Fin n` (`copies m x`), correctness required on such inputs only; reason: the paper's promise (p. 16); the total version is the lift $f^{\uparrow m}$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Theorem 21, p. 16

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Theorem 21** (arXiv:2601.03243v1, p. 16). If `f` is exactly computed by constant-depth
polynomial-size classical circuits of symmetric gates, then a constant-depth polynomial-size QAC
circuit, given `m = poly(n)` identical copies of `x`, outputs `f(x)` with probability at least
`1 − 2^{−poly(n)}`. For every prescribed exponent `c` the error is at most `2^{−n^c}`; `m(n)` is
fixed per input length, `1 ≤ m(n) ≤ K(n+1)^K`, and correctness is required on copy inputs only. -/
theorem theorem_21 (f : (n : ℕ) → (Fin n → Bool) → Bool) (hf : InSymCircuits f) (c : ℕ) :
    ∃ (D K : ℕ) (m : ℕ → ℕ), ∀ n : ℕ, 1 ≤ m n ∧ m n ≤ K * (n + 1) ^ K ∧
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          1 - ((2 : ℝ) ^ (n ^ c))⁻¹ ≤ outputProb C inp out (copies (m n) x) (f n x) := by sorry

end QACTC0
