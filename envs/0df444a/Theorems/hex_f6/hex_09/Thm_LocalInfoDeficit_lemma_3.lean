-- Prove2me | Theorems.hex_f6.hex_09.Thm_LocalInfoDeficit_lemma_3
-- name    : LocalInfoDeficit.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:55.847789+00:00
-- url     : https://prove2.me/theorems/f60957ce-0ce8-5165-87a4-91fbad5a7da1
-- title:
--   Lemma 3 — every state other than the maximally mixed state has $I_l>0$
-- statement:
--   For every state $\rho\ne\mathbf 1/D$ of any configuration, local information can be drawn from it:
--
--   $$
--   I_l(\rho)>0.
--   $$
--
--   Differences from the source:
--   - generalization: ρ on C^d ⊗ C^d (two parties; 'the generalization to many parties is straightforward') → any finite set of parties and any elementary subsystems of any dimensions; reason: the paper asserts the many-party case; C^d ⊗ C^d is an instance
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Lemma 3, p. 24

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit

open Matrix

namespace LocalInfoDeficit

/-- **Lemma 3** (arXiv:quant-ph/0410090v1, Lemma 3, p. 24). From any state other than the maximally mixed state we can
draw local information: `Il(ρ) > 0` whenever `ρ ≠ 1/D`. Any finite set of parties and any subsystem
dimensions (the paper proves `ℂ^d ⊗ ℂ^d` and calls the many-party case straightforward). -/
theorem lemma_3 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hmix : ρ ≠ ((Fintype.card (Sp d) : ℂ)⁻¹) • (1 : Matrix (Sp d) (Sp d) ℂ)) :
    0 < localisable own ρ := by sorry

end LocalInfoDeficit
