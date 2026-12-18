-- Prove2me | Theorems.hex_fa.hex_63.Thm_RobustQAC0_lemma_7
-- name    : RobustQAC0.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:22.016483+00:00
-- url     : https://prove2.me/theorems/fa6370b9-6fab-5872-a6e2-8f027dce951d
-- title:
--   Lemma 7 — coherent Bernoulli sampler from $H$ and generalized Toffoli: acceptance probability within $\delta$ of $p$, $O(\log^2(1/\delta))$ qubits and gates, constant depth
-- statement:
--   There are constants $c,D$ such that for every $p\in[0,1]$ and $0<\delta<\tfrac12$ there is a circuit $W_p$ on $r+1$ qubits consisting only of Hadamard and generalized Toffoli gates $U_{\mathrm{AND}_k}$ ($k\ge1$), with $r\le c\lceil\log_2(1/\delta)\rceil^2$, at most $c\lceil\log_2(1/\delta)\rceil^2$ gates and depth at most $D$, such that the probability $\tilde p$ that the last qubit of $W_p|0^r\rangle|0\rangle$ measures to $1$ satisfies $|\tilde p-p|\le\delta$. Equivalently, $W_p|0^r\rangle|0\rangle=\sqrt{1-\tilde p}\,|\phi_0\rangle|0\rangle+\sqrt{\tilde p}\,|\phi_1\rangle|1\rangle$ with normalized $|\phi_0\rangle,|\phi_1\rangle$ and $|\tilde p-p|\le\delta$ (Eq. (2)). The depth bound $D$ does not depend on $p$ or $\delta$.
--
--   Differences from the source:
--   - encoding: the decomposition (2) $W_p|0^r\rangle|0\rangle=\sqrt{1-\tilde p}|\phi_0\rangle|0\rangle+\sqrt{\tilde p}|\phi_1\rangle|1\rangle$ with $|\tilde p-p|\le\delta$ → $\tilde p$ is the probability that the last qubit of $W|0^{r+1}\rangle$ measures to $1$; reason: with normalized $|\phi_0\rangle,|\phi_1\rangle$ the two are equivalent: $\tilde p$ is the squared norm of the $|1\rangle$-branch
--   - encoding: $r=O(\log^2(1/\delta))$, $O(\log^2(1/\delta))$ gates, depth independent of $p$ and $\delta$ → $r\le c\lceil\log_2(1/\delta)\rceil^2$, gate count $\le c\lceil\log_2(1/\delta)\rceil^2$, depth $\le D$, with $c,D$ chosen before $p,\delta$; reason: for $\delta<1/2$, $1<\log_2(1/\delta)\le\lceil\log_2(1/\delta)\rceil\le2\log_2(1/\delta)$, so this is the $O$-bound with explicit uniform constants
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Lemma 7, p. 10

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit

namespace RobustQAC0

open QAlgorithms

/-- **Lemma 7** (coherent Bernoulli sampler), arXiv:2610.02154v1, p. 10. There are constants
`c, D` such that for every `p ∈ [0, 1]` and `0 < δ < 1/2` there is a circuit `W_p` on `r + 1`
qubits consisting only of Hadamard and generalized Toffoli gates (`U_{AND_k}`, `k ≥ 1`), with
`r ≤ c ⌈log₂(1/δ)⌉²`, at most `c ⌈log₂(1/δ)⌉²` gates and depth `≤ D` (independent of `p` and
`δ`), such that the probability `p̃` that the last qubit of `W_p|0^r⟩|0⟩` measures to `1`
satisfies `|p̃ − p| ≤ δ`. (This is Eq. (2): writing
`W_p|0^r⟩|0⟩ = √(1 − p̃)|φ0⟩|0⟩ + √p̃|φ1⟩|1⟩` with normalized `|φ0⟩, |φ1⟩`, `p̃` is exactly that
probability.) -/
theorem lemma_7 :
    ∃ c D : ℕ, ∀ p δ : ℝ, 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 / 2 →
      ∃ (r : ℕ) (W : LCircuit hToffoliGates (r + 1)),
        r ≤ c * ⌈Real.logb 2 (1 / δ)⌉₊ ^ 2 ∧
        W.gateCount ≤ c * ⌈Real.logb 2 (1 / δ)⌉₊ ^ 2 ∧
        W.depth ≤ D ∧
        |probEvent (act W.unitary (zeroKet (r + 1))) (fun z => z (Fin.last r) = true) - p| ≤ δ := by sorry

end RobustQAC0
