-- Prove2me | Theorems.hex_f0.hex_0b.Thm_WernerNondistill_proposition_5_1
-- name    : WernerNondistill.proposition_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:50.889483+00:00
-- url     : https://prove2.me/theorems/f00b63c5-5b4e-5b94-b492-a83d70188516
-- title:
--   Proposition 5.1 — $H_\psi=I+\frac12\rho-\rho_{UQ}\otimes I_V-I_U\otimes\rho_{VQ}\succeq0$ for a maximally mixed qubit marginal
-- statement:
--   Let $Q=\mathbb C^2$ and let $\psi\in U\otimes V\otimes Q$ be a unit vector with $\rho_Q=\mathrm{Tr}_{UV}|\psi\rangle\langle\psi|=\frac12I_Q$. With $\rho=|\psi\rangle\langle\psi|$, $\rho_{UQ}=\mathrm{Tr}_V\rho$, $\rho_{VQ}=\mathrm{Tr}_U\rho$,
--   $$H_\psi=I_{UVQ}+\tfrac12\rho-\rho_{UQ}\otimes I_V-I_U\otimes\rho_{VQ}\succeq0,$$
--   identity factors in their natural tensor positions.
--
--   Differences from the source:
--   - encoding: identity factors placed in their natural tensor positions → explicit entries of ρ_UQ ⊗ I_V and I_U ⊗ ρ_VQ on ((U×V)×Fin 2)²; reason: same operators
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Proposition 5.1, p. 10

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Proposition 5.1, p. 10: "(Qubit-marginal operator inequality). Let `Q = ℂ²`, and let
`ψ ∈ U ⊗ V ⊗ Q` be a unit vector such that `ρ_Q := Tr_UV |ψ⟩⟨ψ| = ½ I_Q` (53). Write `ρ = |ψ⟩⟨ψ|`,
`ρ_UQ = Tr_V ρ`, `ρ_VQ = Tr_U ρ`. Then `H_ψ := I_UVQ + ½ρ − ρ_UQ ⊗ I_V − I_U ⊗ ρ_VQ ⪰ 0` (54), where
identity factors are placed in their natural tensor positions."
-/

open Matrix
open scoped ComplexOrder

namespace WernerNondistill

/-- **Proposition 5.1.** For a unit `ψ ∈ U ⊗ V ⊗ ℂ²` with maximally mixed qubit marginal,
`H_ψ = I + ½ρ − ρ_UQ ⊗ I_V − I_U ⊗ ρ_VQ ⪰ 0`. -/
theorem proposition_5_1 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (ψ : (U × V) × Fin 2 → ℂ) (hψ : IsAdmissible ψ) : (Hpsi ψ).PosSemidef := by sorry

end WernerNondistill
