-- Prove2me | Theorems.hex_ee.hex_cc.Thm_QACTC0_lemma_22
-- name    : QACTC0.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:49.16685+00:00
-- url     : https://prove2.me/theorems/eecc221c-4aee-50b0-b646-f16aca68a7a2
-- title:
--   Lemma 22 — a copy-promise computation with error $\varepsilon$ lifts to $f^{\uparrow m}$ with error $\varepsilon$
-- statement:
--   **Lemma 22.** Let $1\le m(n)\le K_0(n+1)^{K_0}$ and $\varepsilon:\mathbb N\to\mathbb R$. If constant-depth polynomial-size QAC circuits compute $f_n(x)$ with probability at least $1-\varepsilon(n)$ on $m(n)$ identical copies of every $x\in\{0,1\}^n$, then constant-depth polynomial-size QAC circuits compute the lift $f_n^{\uparrow m(n)}$ (Eq. (5)) with probability at least $1-\varepsilon(n)$ on every input $X\in(\{0,1\}^n)^{m(n)}$.
--
--   Differences from the source:
--   - encoding: a Boolean function $f:\{0,1\}^n\to\{0,1\}$ in a constant-depth polynomial-size statement → a family `f : (n : ℕ) → (Fin n → Bool) → Bool`, constants chosen before $n$; reason: standing assumption of the paper (pp. 8–10); same instances
--   - encoding: $m\le\mathrm{poly}(n)$ → $1\le m(n)\le K(n+1)^K$; reason: the lift is defined for $m\ge1$ (Eq. (5))
--   - encoding: given $m$ identical copies $|x,x,\dots,x\rangle$ → input $(j,i)\mapsto x_i$ on `Fin m × Fin n` (`copies m x`), correctness required on such inputs only; reason: the paper's promise (p. 16); the total version is the lift $f^{\uparrow m}$
--   - encoding: QAC circuits of one-qubit and generalized Toffoli gates; depth = number of gate layers → the published `GeoQAC.QACCircuit` (one-qubit layers between generalized-CZ layers; depth = number of CZ layers); reason: $U_{\mathrm{AND}}=(I\otimes H)\,CZ\,(I\otimes H)$ and one-qubit layers absorb the Hadamards; same circuits, depth within a constant factor, so constant depth is unchanged
--   - encoding: polynomial size of the lifted circuit (input length $n\cdot m(n)$) → at most $K(n+1)^K$ qubits; reason: with $m(n)$ polynomial in $n$, polynomial in $n$ and in $n\cdot m(n)$ agree
--   - encoding: input $|x\rangle|0^a\rangle|0\rangle$, the last qubit measured → inputs at an injective placement `inp`, $|0\rangle$ on all other qubits, any output qubit `out`; reason: the order of the qubits is immaterial
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Lemma 22, p. 17

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Lemma 22** (arXiv:2601.03243v1, p. 17). If `f` is computed by constant-depth polynomial-size QAC
circuits from `m ≤ poly(n)` identical input copies with error `ε`, then the lift `f^{↑m}` of
Eq. (5) (`f(x^{(1)})` if all `m` blocks agree, `0` otherwise) is computed by constant-depth
polynomial-size QAC circuits with error `ε` on every input of `m` blocks. -/
theorem lemma_22 (f : (n : ℕ) → (Fin n → Bool) → Bool) (m : ℕ → ℕ) (ε : ℕ → ℝ)
    (hm : ∃ K : ℕ, ∀ n, 1 ≤ m n ∧ m n ≤ K * (n + 1) ^ K)
    (hf : ∃ D K : ℕ, ∀ n : ℕ,
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          1 - ε n ≤ outputProb C inp out (copies (m n) x) (f n x)) :
    ∃ D K : ℕ, ∀ n : ℕ,
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ X : Fin (m n) → Fin n → Bool,
          1 - ε n ≤ outputProb C inp out (blocks X) (lift (f n) X) := by sorry

end QACTC0
