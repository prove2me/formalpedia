-- Prove2me | Theorems.hex_e5.hex_59.Thm_ProductStateApprox_lemma_18_2
-- name    : ProductStateApprox.lemma_18_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:13.893183+00:00
-- url     : https://prove2.me/theorems/e55984ef-5c9e-58e0-9f59-4870ffd31376
-- title:
--   Lemma 18, part 2 (Multipartite-to-Bipartite) — $I(Q_1:\dots:Q_k|R)=\sum_jI(Q_1\dots Q_{j-1}:Q_j|R)$
-- statement:
--   For $k\ge2$ systems $Q_1,\dots,Q_k$ and a quantum-classical state $\sum_rp_r\rho_r\otimes|r\rangle\langle r|_R$,
--   $$I(Q_1:\dots:Q_k|R)=I(Q_1:Q_2|R)+I(Q_1Q_2:Q_3|R)+\dots+I(Q_1\dots Q_{k-1}:Q_k|R),$$
--   the left side as in (24) and each term on the right the Section 1.2 conditional mutual information of the quantum-classical state.
--
--   Differences from the source:
--   - reading: I(Q1:…:Qk|R) for a state on Q1…Qk R → R a classical register: the state Σ_r p_r ρ_r ⊗ |r⟩⟨r| given by a probability vector p and states ρ_r; reason: (24) defines the conditional multipartite mutual information only for quantum-classical states
--   - reading: Q1 : … : Qk → k ≥ 2 sites Fin k (sites 0, …, k−1); the term of site j ≥ 1 is I(Q_{<j} : Q_j | R); reason: the printed right side starts with I(Q1 : Q2 | R)
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 2 (Multipartite-to-Bipartite), p. 19

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 2 (Multipartite-to-Bipartite), Eq. (26), p. 19: for a quantum-classical state
`Σ_r p_r ρ_r ⊗ |r⟩⟨r|_R` on `Q_1 … Q_k R` (`k ≥ 2`),
`I(Q_1 : … : Q_k | R) = I(Q_1 : Q_2 | R) + I(Q_1Q_2 : Q_3 | R) + … + I(Q_1…Q_{k−1} : Q_k | R)`,
the left side as in (24) and each term the conditional mutual information of Section 1.2 of the
quantum-classical state (sites `0, …, k−1`; the term for site `j ≥ 1` is `I(Q_{<j} : Q_j | R)`). -/
theorem lemma_18_2 {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)] {R : Type} [Fintype R] [DecidableEq R] (p : R → ℝ) (hp : IsProb p)
    (ρ : R → Matrix (∀ i, Q i) (∀ i, Q i) ℂ) (hρ : ∀ r, IsState (ρ r)) :
    condMultiMI p ρ =
      ∑ j : Fin k, if 1 ≤ j.val then qcCMI p ρ (Finset.univ.filter fun i => i < j) {j} else 0 := by sorry

end ProductStateApprox
