-- Prove2me | Theorems.hex_ea.hex_ca.Thm_EntPurification_eq_10
-- name    : EntPurification.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:16.265579+00:00
-- url     : https://prove2.me/theorems/eacac9ee-734a-551d-9c40-5ce77f1b3bd8
-- title:
--   Eq. (10): $E_p(\rho)\le\min(S(\rho_A),S(\rho_B))$
-- statement:
--   For every bipartite density matrix $\rho$, $E_p(\rho)\le\min(S(\rho_A),S(\rho_B))$.
--
--   Differences from the source:
--   - encoding: E_p(ρ) ≤ min(S(ρ_A), S(ρ_B)) → Ep ρ ≤ S (margA ρ) ∧ Ep ρ ≤ S (margB ρ); reason: x ≤ min(a, b) iff x ≤ a and x ≤ b
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Eq. (10) (Ep ≤ min(S(ρA), S(ρB))), p. 3

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Eq. (10), p. 3.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Eq. (10)** (p. 3). `Ep(ρ) ≤ min(S(ρ_A), S(ρ_B))`. -/
theorem eq_10 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    Ep ρ ≤ S (margA ρ) ∧ Ep ρ ≤ S (margB ρ) := by sorry

end EntPurification
