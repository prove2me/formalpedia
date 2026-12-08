-- Prove2me | Theorems.hex_ff.hex_79.Thm_ModiDiscord_eq_55
-- name    : ModiDiscord.eq_55
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:32.976218+00:00
-- url     : https://prove2.me/theorems/ff79159d-3b6f-53be-8f6e-c1568dc2a8c1
-- title:
--   Sec. III.B.2, Eq. (55) — $\mathrm{tr}(\rho-\chi_\rho)^2=\mathrm{tr}(\rho^2-\chi_\rho^2)$ for dephasings, hence $D_G=\mathrm{tr}(\rho^2-\chi_\rho^2)$
-- statement:
--   For every finite-dimensional state $\rho_{AB}$ and every dephasing $\chi=\sum_k\Pi_k\rho\Pi_k$ by a complete set of orthogonal projectors — a basis $\{|k\rangle\}$ of $AB$, a basis of $A$ ($\Pi_a\otimes1$), or product projectors $\Pi_a\otimes\Pi_b$ — $\mathrm{tr}(\rho-\chi)^2=\mathrm{tr}(\rho^2-\chi^2)$. Hence for the closest classical-quantum (classical-classical) state $\chi_\rho$, which is a dephasing of $\rho$ (Eq. (28)), $D_G=\mathrm{tr}(\rho-\chi_\rho)^2=\mathrm{tr}(\rho^2-\chi_\rho^2)$.
--
--   Differences from the source:
--   - reading: χ_ρ = Σ_k |k⟩⟨k|ρ|k⟩⟨k| the closest classical state → the identity for every dephasing in a basis of AB, of A and in a product basis, and D_G = tr(ρ² − χ_ρ²) at an optimal one-sided (resp. two-sided) dephasing; reason: 'classical' covers the one-sided (CQ) and two-sided (CC) sets, as in Eq. (28)
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.B.2, Eq. (55), p. 18

import Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Eq. (55): `D_G = tr(ρ² − χ_ρ²)`** (Modi et al., arXiv:1112.6238v3, Sec. III.B.2, p. 18). For
every finite-dimensional state `ρ_AB` and every dephasing `χ = Σ_k Π_k ρ Π_k` by a complete set of
orthogonal projectors (a basis of `AB`, of `A` as `Π_a ⊗ 1`, or product projectors `Π_a ⊗ Π_b`),
`tr(ρ − χ)² = tr(ρ² − χ²)`; hence, at the closest classical-quantum (classical-classical) state,
which is such a dephasing (Eq. (28)), `D_G = tr(ρ² − χ_ρ²)`. -/
theorem eq_55 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ g : OrthonormalBasis (A × B) ℂ (EuclideanSpace ℂ (A × B)),
        Matrix.trace ((ρ - ∑ k, basisProj g k * ρ * basisProj g k) ^ 2) =
          Matrix.trace (ρ ^ 2 - (∑ k, basisProj g k * ρ * basisProj g k) ^ 2)) ∧
    (∀ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), Matrix.trace ((ρ - dephaseA e ρ) ^ 2) = Matrix.trace (ρ ^ 2 - (dephaseA e ρ) ^ 2)) ∧
    (∀ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)), Matrix.trace ((ρ - dephaseAB e f ρ) ^ 2) =
        Matrix.trace (ρ ^ 2 - (dephaseAB e f ρ) ^ 2)) ∧
    (∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), geomDiscordCQ ρ = hsNormSq (ρ - dephaseA e ρ) ∧
        geomDiscordCQ ρ = (Matrix.trace (ρ ^ 2 - (dephaseA e ρ) ^ 2)).re) ∧
    (∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)), geomDiscordCC ρ = hsNormSq (ρ - dephaseAB e f ρ) ∧
        geomDiscordCC ρ = (Matrix.trace (ρ ^ 2 - (dephaseAB e f ρ) ^ 2)).re) := by sorry

end ModiDiscord
