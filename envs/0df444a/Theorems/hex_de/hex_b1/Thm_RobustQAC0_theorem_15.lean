-- Prove2me | Theorems.hex_de.hex_b1.Thm_RobustQAC0_theorem_15
-- name    : RobustQAC0.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:48.612204+00:00
-- url     : https://prove2.me/theorems/deb1476e-0e96-57a0-9d1f-9d9486c30956
-- title:
--   Theorem 15 — unary random selector in QAC0: output $e_i$ for $i$ uniform on $S(x)$ with probability $\ge1-\delta$, else $0^n$; $0^n$ on $x=0^n$
-- statement:
--   For every $c$ there are $D,e$ such that for every $n\ge1$ and every $\delta\in(0,\tfrac12)$ with $\log_2(1/\delta)\le c(1+\log_2n)^c$ there is a QAC circuit with $n$ input qubits, $a$ ancillas and an $n$-qubit output register $Y$, of depth at most $D$ and size at most $e(n+1)^e$, such that for every $x\in\{0,1\}^n$, writing $P_x(y)$ for the probability that measuring $Y$ gives $y$:
--   1. if $x=0^n$, then $P_x(0^n)=1$;
--   2. if $x\ne0^n$, then measuring $Y$ gives either $0^n$ or $e_i$ with $i\in S(x)$, where $i$ is uniformly random in $S(x)$ ($P_x(e_i)=P_x(e_j)$ for $i,j\in S(x)$); and with probability $\sum_{i\in S(x)}P_x(e_i)\ge1-\delta$ the latter case happens.
--
--   Differences from the source:
--   - reading: "$\log(1/\delta)=\mathrm{polylog}(n)$" → for every $c$ there are $D,e$ (depending on $c$ only) that work for all $n\ge1$ and all $\delta$ with $\log_2(1/\delta)\le c(1+\log_2n)^c$; reason: every polylogarithmic bound is below $c(1+\log_2n)^c$ for some $c$; the base of the logarithm is absorbed by $c$; constant depth and polynomial size are uniform in $n$ and $\delta$
--   - reading: "$i$ is uniformly random in $S(x)$" → $P_x(e_i)=P_x(e_j)$ for all $i,j\in S(x)$, and every outcome other than $0^n$ and the $e_i$, $i\in S(x)$, has probability $0$; reason: the distribution of $Y$ restricted to the indicator outcomes is uniform on $S(x)$ (p. 23: "the survivor conditional on success is ... uniform on $S(x)$")
--   - reading: "with probability at least $1-\delta$, the latter case happens" → $\sum_{i\in S(x)}P_x(e_i)\ge1-\delta$; reason: the latter case is the outcome $e_i$ with $i\in S(x)$
--   - encoding: a circuit with input $x$, ancillas and output register $Y$ → a QAC circuit on $n+a+\ell$ wires run on $|x\rangle|0^a\rangle|0^\ell\rangle$; depth $\le D$, size $\le e(n+1)^e$; reason: register layout; "constant-depth, polynomial-size" with explicit constants
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Theorem 15, p. 22

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns

namespace RobustQAC0

open QAlgorithms

/-- **Theorem 15** (unary random selector), arXiv:2610.02154v1, p. 22. "`log(1/δ) = polylog(n)`"
is read with a free exponent: for every `c` there are `D, e` (depending on `c` only) such that for
every `n ≥ 1` and every `δ ∈ (0, 1/2)` with `log₂(1/δ) ≤ c (1 + log₂ n)^c` there is a QAC circuit
on `n + a + n` qubits (input `x`, `a` ancillas, `n`-qubit output register `Y`, ancillas and `Y`
starting in `|0⟩`) of depth `≤ D` and size `≤ e (n + 1)^e` such that, with `P_x(y)` the
probability that `Y` measures to `y`:
1. if `x = 0^n`, then `P_x(0^n) = 1`;
2. if `x ≠ 0^n`, then `Y` gives either `0^n` or `e_i` with `i ∈ S(x)` (every other outcome has
   probability `0`), `i` is uniformly random in `S(x)` (`P_x(e_i) = P_x(e_j)` for
   `i, j ∈ S(x)`), and the latter case happens with probability `Σ_{i∈S(x)} P_x(e_i) ≥ 1 − δ`. -/
theorem theorem_15 :
    ∀ c : ℕ, ∃ D e : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      Real.logb 2 (1 / δ) ≤ c * (1 + Real.logb 2 n) ^ c →
      ∃ (a : ℕ) (C : LCircuit qacGates (n + a + n)),
        C.depth ≤ D ∧ C.size ≤ e * (n + 1) ^ e ∧
        ∀ x : Qubits n,
          (x = (fun _ => false) → outProb a n C.unitary x (fun _ => false) = 1) ∧
          (x ≠ (fun _ => false) →
            (∀ y : Qubits n, outProb a n C.unitary x y ≠ 0 →
              y = (fun _ => false) ∨ ∃ i ∈ support x, y = indicator i) ∧
            (∀ i ∈ support x, ∀ j ∈ support x,
              outProb a n C.unitary x (indicator i) = outProb a n C.unitary x (indicator j)) ∧
            1 - δ ≤ ∑ i ∈ support x, outProb a n C.unitary x (indicator i)) := by sorry

end RobustQAC0
