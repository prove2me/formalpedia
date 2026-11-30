-- Prove2me | Theorems.hex_f0.hex_38.Thm_PauliMixedness_Randomized_Aux_basis_energy_le
-- name    : PauliMixedness.Randomized.Aux.basis_energy_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:50.07354+00:00
-- url     : https://prove2.me/theorems/f03819b9-3f08-5b05-a664-994be36435af
-- title:
--   Energy visible in one basis is at most $L$
-- statement:
--   For any matrix $\rho$ and Pauli setting $P$,
--
--   $$\sum_{\emptyset\ne S\subseteq[N]}\alpha_P(S)^2\le L=\sum_{Q\ne I}\alpha_Q^2,$$
--
--   since the words $P^S$ for $S\ne\emptyset$ are distinct nonidentity Pauli words. This is used in the proof of Theorem 1.1 to show that the outcome distribution of a good basis is correlation-concentrated.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, proof of Theorem 1.1, p.17

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

namespace PauliMixedness.Randomized.Aux

/-- The coefficients visible in one basis P are a sub-family of all nonidentity
Pauli coefficients: Σ_{S≠∅} α_P(S)² ≤ L. -/
theorem basis_energy_le (N : ℕ) (ρ : Operator N) (P : Setting N) :
    (∑ S : Finset (Fin N), if S = ∅ then 0 else basisCoeff ρ P S ^ 2) ≤ totalPauliEnergy ρ := by sorry

end PauliMixedness.Randomized.Aux
