-- Prove2me | Theorems.hex_f6.hex_3a.Thm_IntrinsicCutCost_lemma_3_3
-- name    : IntrinsicCutCost.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:17.165596+00:00
-- url     : https://prove2.me/theorems/f63a2f9a-1483-5812-bd83-79d15c4cb484
-- title:
--   Lemma 3.3: code-state mutual information and correctable regions
-- statement:
--   Let $P_1,\dots,P_r$ be independent commuting signed Pauli generators of an $[[n,k,d]]$ stabilizer code with binary space $S$, and let $\omega=\Pi_0/2^k$ be its maximally mixed code state. For every data region $U$, with entropies in bits,
--
--   $$
--   I(U:U^c)_\omega=S(\omega_U)+S(\omega_{U^c})-S(\omega)=\chi_U(S).
--   $$
--
--   If erasure of $U$ is correctable (every code state has the same reduced state on $U$), then
--
--   $$
--   \chi_U(S)=2S(\omega_U)=2\big(|U|-\dim S_U\big),
--   $$
--
--   and erasure of $U$ is correctable whenever $|U|<d$. In the correctable case every pure code state $|\psi\rangle$ has $\psi_U=\omega_U$, so its entanglement entropy across the cut is $S(\psi_U)=\chi_U(S)/2$.
--
--   The lemma interprets $\chi_U$ as the total correlation of the code state across the cut and, for correctable regions, as twice the entanglement of every pure code state.
--
--   **Formalization Note** The distance is an element of $\mathbb N\cup\{\infty\}$, equal to $\infty$ when no nontrivial logical Pauli exists ($k=0$), so $|U|<d$ is meaningful in every case. Pure code states are unit vectors fixed by $\Pi_0$.
--
--   Differences from the source:
--   - encoding: |U| < d with d the code distance → (|U| : ℕ∞) < distance, distance = ⊤ when no nontrivial logical Pauli exists; reason: a code with k = 0 has no logical operator; every region is then correctable, as the paper's convention requires
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma 3.3, eqs. (3.3)-(3.4), p. 15; Appendix A.2, eqs. (A.4)-(A.10), pp. 34-35

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

namespace IntrinsicCutCost

open Matrix

/-- Lemma 3.3 (arXiv:2609.39705v2, p. 15, eqs. (3.3)-(3.4)): for the maximally mixed code state
`ω = Π₀/2^k` of a stabilizer code with independent commuting generators,
`I(U : Uᶜ)_ω = χ_U(S)`; if erasure of `U` is correctable (in particular if `|U| < d`) then
`χ_U(S) = 2 S(ω_U) = 2(|U| − dim S_U)`, and every pure code state has `ψ_U = ω_U` and
`S(ψ_U) = χ_U(S)/2`.  Entropies are in bits. -/
theorem lemma_3_3 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    vnEntropy (ptrace U C.omega) + vnEntropy (ptrace Uᶜ C.omega) - vnEntropy C.omega =
        (chi C.space (U : Set D) : ℝ) ∧
    (C.Correctable U →
        (chi C.space (U : Set D) : ℝ) = 2 * vnEntropy (ptrace U C.omega) ∧
        (chi C.space (U : Set D) : ℤ) =
          2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)))) ∧
    (((U.card : ℕ∞) < C.distance) → C.Correctable U) ∧
    (C.Correctable U → ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj 0 *ᵥ ψ = ψ →
        ptrace U (Matrix.vecMulVec ψ (star ψ)) = ptrace U C.omega ∧
        vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) =
          (chi C.space (U : Set D) : ℝ) / 2) := by sorry

end IntrinsicCutCost
