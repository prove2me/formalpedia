-- Prove2me | Theorems.hex_f4.hex_27.Thm_QCTradeoff_theorem_4_4
-- name    : QCTradeoff.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:56.258363+00:00
-- url     : https://prove2.me/theorems/f42759cb-a4fb-567d-ba38-083aa58ddf26
-- title:
--   Theorem 4.4 — the quantum-classical trade-off curve: $Q^*(R)=M(E,R)$
-- statement:
--   For every valid finite pure-state ensemble $E=\{|\phi_i\rangle,p_i\}$ on $\mathbb C^d$ and every $R\ge0$, the visible quantum-classical trade-off function equals the single-letter formula
--   $$Q^*(R)=M(E,R),$$
--   where $Q^*(R)$ is the infimum of the qubit rates $Q$ such that $E$ can be visibly compressed to $R$ bits plus $Q$ qubits per signal (Definitions 2.4-2.5), and $M(E,R)$ is the infimum of $S(A:B|C)$ over classical channels $p(j|i)$ into finite alphabets with $S(A:C)\le R$, for the state $\sum_ip_i|i\rangle\langle i|\otimes|\phi_i\rangle\langle\phi_i|\otimes\sum_jp(j|i)|j\rangle\langle j|$.
--
--   Differences from the source:
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 4.4, p. 23

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 4.4** (arXiv:quant-ph/0204038v1, p. 23), the main result: for every valid finite pure-state
ensemble `E` and every `R ≥ 0`, the visible quantum-classical trade-off function equals the
single-letter formula, `Q*(R) = M(E, R)`. -/
theorem theorem_4_4 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R : ℝ) (hR : 0 ≤ R) :
    Qstar E R = Mfun E R := by sorry

end QCTradeoff
