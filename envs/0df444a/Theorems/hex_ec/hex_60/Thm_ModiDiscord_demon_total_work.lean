-- Prove2me | Theorems.hex_ec.hex_60.Thm_ModiDiscord_demon_total_work
-- name    : ModiDiscord.demon_total_work
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:20.879186+00:00
-- url     : https://prove2.me/theorems/ec6042c4-1b8d-5dd0-9be1-fb3a25c174f2
-- title:
--   Sec. II.I.4, Eq. (40) — for demons, the maximal work $\log d_{AB}-S(\rho_{AB})$ is attained by measuring in an eigenbasis of $\rho_{AB}$
-- statement:
--   For every finite-dimensional state $\rho_{AB}$ and every general measurement $\{M_m\}$ on $AB$ ($\sum_mM_m^\dagger M_m=1$), the work of Eq. (40)
--   $$W_t=\log_2d_{AB}-\sum_mp_mS(\rho_{AB|m})-S(\{p_m\})$$
--   satisfies $W_t\le\log_2d_{AB}-S(\rho_{AB})$, with $p_m=\mathrm{tr}(M_m\rho M_m^\dagger)$ and $\rho_{AB|m}=M_m\rho M_m^\dagger/p_m$; and the projective measurement onto any orthonormal eigenbasis of $\rho_{AB}$ attains $W_t=\log_2d_{AB}-S(\rho_{AB})$.
--
--   Differences from the source:
--   - reading: ρ_{AB|m} = M_m ρ_AB M_m† → postState: M_m ρ M_m†/p_m (terms with p_m = 0 multiplied by 0); reason: the entropies in Eq. (40) are of the normalised post-measurement states
--   - reading: the maximal work W_t = log d_AB − S(ρ_AB) is attained by the measurement in the eigenbasis of ρ_AB → the bound for every measurement, and equality for every orthonormal eigenbasis (degenerate spectra included); reason: 'the eigenbasis' is any eigenbasis when the spectrum is degenerate
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.I.4, Eq. (40), p. 12

import Definitions.hex_4f.hex_5c.Def_ModiDiscord_Measurements

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Projective measurements are optimal for demons** (Modi et al., arXiv:1112.6238v3,
Sec. II.I.4, Eq. (40), p. 12). For every finite-dimensional state `ρ_AB` and every general
measurement with operators `{M_m}` on `AB` (`Σ_m M_m† M_m = 1`, finitely many outcomes), the work
`W_t = log₂ d_AB − Σ_m p_m S(ρ_{AB|m}) − S({p_m})` (with the normalised post-measurement states
`ρ_{AB|m} = M_m ρ M_m†/p_m`) is at most `log₂ d_AB − S(ρ_AB)`, and this maximal work is attained by
the measurement in an eigenbasis of `ρ_AB`. -/
theorem demon_total_work {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ (n : ℕ) (M : Fin n → Matrix (A × B) (A × B) ℂ), ∑ m, (M m)ᴴ * M m = 1 →
        workTotal ρ M ≤ Real.logb 2 (Fintype.card (A × B)) - QAlgorithms.vnEntropy ρ) ∧
    (∀ g : OrthonormalBasis (A × B) ℂ (EuclideanSpace ℂ (A × B)),
        (∀ i j, i ≠ j → (fun x => star (g i x)) ⬝ᵥ (ρ *ᵥ fun x => g j x) = 0) →
        workTotal ρ (basisProj g) = Real.logb 2 (Fintype.card (A × B)) - QAlgorithms.vnEntropy ρ) := by sorry

end ModiDiscord
