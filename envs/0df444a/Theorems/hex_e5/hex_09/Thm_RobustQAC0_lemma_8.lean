-- Prove2me | Theorems.hex_e5.hex_09.Thm_RobustQAC0_lemma_8
-- name    : RobustQAC0.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:56.007863+00:00
-- url     : https://prove2.me/theorems/e50998a7-4047-5c24-b9de-d675f23a2ae3
-- title:
--   Lemma 8 — direct synthesis of $U_\theta$: a constant-depth $\{H\}\cup$Toffoli circuit on $O(\log^2(1/\varepsilon))+1$ qubits approximating $U_\theta$ to $\varepsilon$ with clean ancillas
-- statement:
--   There are constants $c,D$ such that for every $\theta\in\mathbb R$ and $\varepsilon\in(0,\tfrac12)$ there is a circuit $C_\theta$ of depth at most $D$ acting on $n+1$ qubits, $n\le c\lceil\log_2(1/\varepsilon)\rceil^2$, using only Hadamard and generalized Toffoli gates $U_{\mathrm{AND}_k}$ ($k\ge1$), such that
--   $$\big\|C_\theta|0^n\rangle|\psi\rangle-|0^n\rangle U_\theta|\psi\rangle\big\|\le\varepsilon$$
--   for every single-qubit state $|\psi\rangle$, where $U_\theta=\cos\theta\,Z+\sin\theta\,X$. The depth bound $D$ does not depend on $\theta$ or $\varepsilon$.
--
--   Differences from the source:
--   - encoding: "constant-depth circuit", $n=O(\log^2(1/\epsilon))$ → depth $\le D$ and $n\le c\lceil\log_2(1/\varepsilon)\rceil^2$ with $c,D$ chosen before $\theta,\varepsilon$; reason: for $\varepsilon<1/2$ the ceiling is within a factor 2 of $\log_2(1/\varepsilon)$; constant depth means one bound for all $\theta,\varepsilon$
--   - encoding: single-qubit states $|\psi\rangle$ → unit vectors of `EuclideanSpace ℂ (Qubits 1)`; ancillas on wires $0,\dots,n-1$, data on wire $n$; reason: the paper's $|0^n\rangle|\psi\rangle$ ordering
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Lemma 8, p. 11

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_93.hex_43.Def_RobustQAC0_Approx

namespace RobustQAC0

open QAlgorithms

/-- **Lemma 8** (direct synthesis of `U_θ`), arXiv:2610.02154v1, p. 11. There are constants
`c, D` such that for every `θ ∈ ℝ` and `ε ∈ (0, 1/2)` there is a circuit `C_θ` of depth `≤ D`
(constant depth, independent of `θ` and `ε`) acting on `n + 1` qubits, `n ≤ c ⌈log₂(1/ε)⌉²`,
using only Hadamard and generalized Toffoli gates (`U_{AND_k}`, `k ≥ 1`), such that
`‖C_θ|0^n⟩|ψ⟩ − |0^n⟩U_θ|ψ⟩‖ ≤ ε` for every single-qubit state `|ψ⟩`
(`ApproximatesWithAncillas`, Definition 5), where `U_θ = cos θ Z + sin θ X` (Eq. (1)). -/
theorem lemma_8 :
    ∃ c D : ℕ, ∀ θ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (n : ℕ) (C : LCircuit hToffoliGates (n + 1)),
        n ≤ c * ⌈Real.logb 2 (1 / ε)⌉₊ ^ 2 ∧
        C.depth ≤ D ∧
        ApproximatesWithAncillas n C.unitary (uTheta θ) ε := by sorry

end RobustQAC0
