-- Prove2me | Theorems.hex_ff.hex_fa.Thm_ModiDiscord_separable_iff_reduced_cc
-- name    : ModiDiscord.separable_iff_reduced_cc
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:00.164487+00:00
-- url     : https://prove2.me/theorems/fffa4349-a2de-5ef0-bb70-0315d5477211
-- title:
--   Sec. III.D.8, Eq. (70) — $\rho_{AB}$ is separable iff it is the reduction of a classical-classical state of $AA':BB'$
-- statement:
--   For every finite-dimensional state $\rho_{AB}$: $\rho_{AB}$ is separable, $\rho_{AB}=\sum_ip_i\rho^i_A\otimes\rho^i_B$ (Eq. (70)), if and only if there are finite ancillas $A'$, $B'$ and a state $\chi_{AA'BB'}$ that is classical-classical in the cut $AA':BB'$ with $\mathrm{tr}_{A'B'}\chi=\rho_{AB}$.
--
--   Differences from the source:
--   - encoding: a state on a larger Hilbert space χ_{AA'BB'} that has ρ_AB as a subsystem → ancillas A' = Fin n, B' = Fin m of every finite dimension, χ on (A × Fin n) × (B × Fin m) with tr_{A'B'} χ = ρ; reason: every finite-dimensional ancilla is some Fin n; 'subsystem' is the partial trace
--   - encoding: classical-classical: Σ p_ab Π_a ⊗ Π_b with complete rank-one bases (Eq. (17)) → published IsClassicalClassical with orthonormal families; reason: an orthonormal family extends to a basis with zero weights; same states
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.D.8, Eq. (70), p. 21

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Separability via classical-classical extensions** (Modi et al., arXiv:1112.6238v3,
Sec. III.D.8, Eq. (70), p. 21). A state `ρ_AB` is separable, `ρ_AB = Σ_i p_i ρ^i_A ⊗ ρ^i_B`, iff
there is a state `χ_{AA'BB'}` on a larger space (finite ancillas `A' = Fin n`, `B' = Fin m` of any
dimensions) that is classical-classical in the cut `AA' : BB'` and has `ρ_AB` as its subsystem,
`tr_{A'B'} χ = ρ_AB`. -/
theorem separable_iff_reduced_cc {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    MadhokDiscord.IsSeparable ρ ↔
      ∃ (n m : ℕ) (χ : Matrix ((A × Fin n) × (B × Fin m)) ((A × Fin n) × (B × Fin m)) ℂ),
        QAlgorithms.IsDensityMatrix χ ∧ NoLocalBroadcast.Broadcast.IsClassicalClassical χ ∧
        (Matrix.of fun p q : A × B =>
          ∑ i : Fin n, ∑ j : Fin m, χ ((p.1, i), (p.2, j)) ((q.1, i), (q.2, j))) = ρ := by sorry

end ModiDiscord
