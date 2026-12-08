-- Prove2me | Theorems.hex_fa.hex_38.Thm_QACTC0_copy_complexity_remark
-- name    : QACTC0.copy_complexity_remark
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:25.018589+00:00
-- url     : https://prove2.me/theorems/fa38921f-96e6-519f-99e4-3828ea7609e4
-- title:
--   Copy-complexity bound (remark after Corollary 30) — every symmetric function from $n^2/\mathrm{polylog}(n)$ copies
-- statement:
--   **Copy-complexity bound** (remark after Corollary 30). For every exponent $c'$ there are a depth $D$, a constant $K$ and a threshold $N$ such that for every $n\ge N$ and every symmetric $f:\{0,1\}^n\to\{0,1\}$, some depth-$D$ QAC circuit on at most $K(n+1)^K$ qubits computes $f(x)$ with probability at least $2/3$ from $m=\lceil n^2/(\log_2 n)^{c'}\rceil$ identical copies of $x$. That is, the copy complexity of every $n$-bit symmetric function is at most $n^2/\mathrm{polylog}(n)$.
--
--   Differences from the source:
--   - reading: copy complexity (not defined formally in the paper) → the number of identical copies from which constant-depth polynomial-size QAC circuits decide the function with error at most $1/3$; reason: the bounded-error convention of $\mathsf{BQAC}^0$ (p. 10) and Theorem 2's 'bounded error'
--   - reading: $n^2/\mathrm{polylog}(n)$ → $\lceil n^2/(\log_2 n)^{c'}\rceil$ for every prescribed $c'$, for $n\ge N$; reason: same reading of polylog as Corollary 30
--   - reading: every $n$-bit symmetric function → one depth $D$ and one $K$ for all symmetric $f$ on $n$ bits; reason: constants chosen before the instance
--   - encoding: given $m$ identical copies $|x,x,\dots,x\rangle$ → input $(j,i)\mapsto x_i$ on `Fin m × Fin n` (`copies m x`), correctness required on such inputs only; reason: the paper's promise (p. 16); the total version is the lift $f^{\uparrow m}$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size (gates plus qubits) → at most $K(n+1)^K$ qubits at a fixed depth $D$; reason: a depth-$D$ circuit on $q$ qubits has at most $(2D+1)q$ gates, so the bounds are equivalent
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Copy-complexity bound (remark after Corollary 30, p. 26), p. 26

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Copy-complexity bound** (remark after Corollary 30; arXiv:2601.03243v1, p. 26). The copy
complexity of every `n`-bit symmetric function is at most `n²/polylog(n)`: for every exponent `c'`
there are a depth `D`, a size constant `K` and a threshold `N` such that for `n ≥ N` every
symmetric `f` on `n` bits is decided with error at most `1/3` by a depth-`D` QAC circuit on
`q ≤ K(n+1)^K` qubits from `m = ⌈n²/(log₂ n)^{c'}⌉` identical copies of the input. -/
theorem copy_complexity_remark (c' : ℕ) :
    ∃ D K N : ℕ, ∀ n m : ℕ, N ≤ n → m = ⌈(n : ℝ) ^ 2 / Real.logb 2 n ^ c'⌉₊ →
      ∀ f : (Fin n → Bool) → Bool, IsSymmetric f →
        ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin m × Fin n ↪ Fin q) (out : Fin q),
          q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
            2 / 3 ≤ outputProb C inp out (copies m x) (f x) := by sorry

end QACTC0
