-- Prove2me | Theorems.hex_f6.hex_7d.Thm_StreamDQI_lemma_4_3
-- name    : StreamDQI.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:06.084646+00:00
-- url     : https://prove2.me/theorems/f67d0c21-072d-562d-801d-afafccbcc6d1
-- title:
--   Lemma 4.3 (p. 19): one-pass exact preparation of |Ψ⟩ in O(qℓ log q) space and poly(q, ℓ) time
-- statement:
--   For every $\lambda\in(0,1/2)$ and $\theta=\lambda(1-|\Sigma|^{-2})$, one pass over the stream of Problem 3.3 suffices to prepare $|\Psi\rangle$ of (4.4) exactly with $O(q\ell\log q)$ space and $\mathrm{poly}(q,\ell)$ preprocessing-update-postprocessing time: there are an absolute $C$ and a fixed polynomial bound $c(q\ell)^c$ such that for every prime $q\ge3$ and $\ell\ge1$ a one-pass quantum streaming algorithm with at most $Cq\ell\log_2q$ qubits and preprocessing, update and postprocessing gate counts at most $c(q\ell)^c$ ends, on every instance and every stream order, exactly in the pure state holding $|\Psi\rangle$ in binary on a register and a fixed configuration on the other qubits.
--
--   **Formalization Note** The streaming models are those of `StreamDQI.Streaming`: quantum algorithms are `QStreamAlg` (qubits initialised to $|0\dots0\rangle$, arbitrary one- and two-qubit gates, measurements and resets; each entry is written into an input register and a fixed update circuit is applied; space = number of qubits, time = number of gates); classical upper-bound algorithms are `CStreamAlg` (randomized straight-line bit-RAM programs with indirect addressing; space = number of bits, time = instructions plus pointer lengths); classical lower bounds quantify over every distribution on deterministic $p$-pass machines with $2^s$ states (`DetStreamAlg`). Solving means: on every instance and every stream order, the output is an $\alpha$-approximate maximizer with probability at least $0.99$ (`QSolves`, `CSolves`).
--
--   Differences from the source:
--   - generalization: λ ∈ (0, 1/4) (Section 4; the proof "applies unchanged to the present λ ∈ (0, 1/2)", Section 5.2, p. 24) → every λ ∈ (0, 1/2); reason: covers both uses of the lemma (Theorems 1.5 and 1.6); specializes to λ ∈ (0, 1/4)
--   - encoding: exactly prepare |Ψ⟩ → the final density matrix equals |φ⟩⟨φ|, φ the binary embedding of Ψ on a register with a fixed configuration on the other qubits; reason: a state on qubits must encode Σ^n; discarding the other qubits leaves exactly |Ψ⟩
-- source:
--   arXiv:2610.01902v2, Lemma 4.3, p. 19

import Mathlib
import Definitions.hex_04.hex_46.Def_StreamDQI_Circuits

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 4.3** (arXiv:2610.01902v2, p. 19). Given one pass over the stream of Problem 3.3, one
can exactly prepare `|Ψ⟩` of (4.4) using `O(q ℓ log q)` space and `poly(q, ℓ)`
preprocessing-update-postprocessing time. Stated for every `λ ∈ (0, 1/2)` (the paper's
`λ ∈ (0, 1/4)` of Section 4 and its extension to `(0, 1/2)` in Section 5.2), with
`θ = λ(1 − |Σ|^{−2})`: there are an absolute `C` and a fixed polynomial bound `c (qℓ)^c` such
that for every prime `q ≥ 3` and `ℓ ≥ 1` a one-pass quantum streaming algorithm with at most
`C q ℓ log₂ q` qubits and preprocessing, per-entry update and postprocessing gate counts at most
`c (qℓ)^c` ends, on every instance and every stream order, exactly in the pure state that holds
`|Ψ⟩` in binary on a register `pos` and a fixed configuration `c₀` on the other qubits. -/
theorem lemma_4_3 : ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∀ lam : ℝ, 0 < lam → lam < 1 / 2 →
    ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      ∃ (A : QStreamAlg q ℓ) (pos : Fin (q - 1) × Fin ℓ × Fin (bw q) ↪ Fin A.m) (c₀ : QReg A.m),
        (A.space : ℝ) ≤ C * q * ℓ * Real.logb 2 q ∧
        (A.preTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.updTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        (A.postTime : ℝ) ≤ c * ((q : ℝ) * ℓ) ^ c ∧
        ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S → ∀ σ : StreamOrder q ℓ,
          A.finalState S σ = pureDM (embedErr pos c₀ (PsiState lam S)) := by sorry

end StreamDQI
