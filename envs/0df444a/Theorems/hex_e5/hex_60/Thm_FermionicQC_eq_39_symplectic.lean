-- Prove2me | Theorems.hex_e5.hex_60.Thm_FermionicQC_eq_39_symplectic
-- name    : FermionicQC.eq_39_symplectic
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:10.714811+00:00
-- url     : https://prove2.me/theorems/e5600336-b8fd-55ef-9d21-9c30a34a4fbd
-- title:
--   Sec. 8, Eq. (39) (pp. 15-16) — Eq. (39): νⱼₖ(U) = W† U[(j,l),(j,k)] W with W a product of symplectic gates
-- statement:
--   Let $(j,k)$ be an edge of a connected graph. If $S_{jk}$ contains a further edge, $\nu_{jk}$ is injective on $\mathcal G$. If $(j,l)$ is an edge with $l\ne k$, there is a unitary $W$ on the edge qubits, a product of the symplectic gates $H$, $\Lambda(\sigma^x)$, $\Lambda(i)$ applied to qubits of $S_{jk}$, with $W\tilde B_jW^\dagger=\sigma^z_{jl}$, $W\tilde B_kW^\dagger=\sigma^z_{jk}$, $W\tilde A_{jk}W^\dagger=-\sigma^y_{jl}\sigma^x_{jk}$, hence $\nu_{jk}(U)=W^\dagger U[(j,l),(j,k)]W$ for every parity-preserving $U$ (39). Symmetrically, if $(k,l)$ is an edge with $l\ne j$, some such $W$ maps $\tilde B_j,\tilde B_k,\tilde A_{jk}$ to $\sigma^z_{jk},\sigma^z_{kl},-\sigma^y_{jk}\sigma^x_{kl}$ and $\nu_{jk}(U)=W^\dagger U[(j,k),(k,l)]W$.
--
--   Differences from the source:
--   - reading: 'W. l. o. g. m > 2, so S_jk contains at least one edge besides (j,k), say, (j,l)' → hypothesis: a further edge (j,l), l ≠ k; the symmetric case of a further edge (k,l), l ≠ j, stated separately; reason: the w.l.o.g. covers both cases; injectivity is stated under 'some further edge'
--   - reading: 'It is easy to show that O(d) applications of these gates are sufficient' → not part of this item; reason: a separate claim without constant or proof, outside the plan (source_scope, V3)
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eq. (39) (pp. 15-16)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, Eq. (39) (pp. 15-16).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, Eq. (39)** (pp. 15-16). Let `(j,k)` be an edge and suppose `S_jk` contains a further edge `(j,l)`,
`l ≠ k`. Then `ν_jk` is injective on `G`, and there is a unitary `W`, a product of the symplectic gates `H`,
`Λ(σ^x)`, `Λ(i)` applied to qubits of `S_jk`, with `W B̃_j W† = σ^z_{jl}`, `W B̃_k W† = σ^z_{jk}`,
`W Ã_jk W† = -σ^y_{jl}σ^x_{jk}`, so that `ν_jk(U) = W† U[(j,l),(j,k)] W` for every parity-preserving `U`. The case
where the further edge is `(k,l)`, `l ≠ j`, is symmetric: `W` maps `B̃_j, B̃_k, Ã_jk` to `σ^z_{jk}, σ^z_{kl},
-σ^y_{jk}σ^x_{kl}` and `ν_jk(U) = W† U[(j,k),(k,l)] W`. -/
theorem eq_39_symplectic (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) (j k : Fin m) (hjk : G.Adj j k) :
    ((∃ l, G.Adj j l ∧ l ≠ k) ∨ (∃ l, G.Adj k l ∧ l ≠ j) →
      ∀ X Y : Op 2, IsParityPreserving X → IsParityPreserving Y →
        nuMap G ε rk j k X = nuMap G ε rk j k Y → X = Y) ∧
    (∀ (l : Fin m) (hjl : G.Adj j l), l ≠ k →
      ∃ W : EOp G.edgeSet, W ∈ unitary (EOp G.edgeSet) ∧
        W ∈ Submonoid.closure {g | IsSymplecticGateOn (edgesAt G j k) g} ∧
        W * bTilde G j * Wᴴ = qubitApply (op1 pauliZ) ![(⟨s(j, l), hjl⟩ : G.edgeSet)] ∧
        W * bTilde G k * Wᴴ = qubitApply (op1 pauliZ) ![(⟨s(j, k), hjk⟩ : G.edgeSet)] ∧
        W * aTilde G ε rk j k * Wᴴ = -(qubitApply (op1 pauliY) ![(⟨s(j, l), hjl⟩ : G.edgeSet)] *
          qubitApply (op1 pauliX) ![(⟨s(j, k), hjk⟩ : G.edgeSet)]) ∧
        ∀ U : Op 2, IsParityPreserving U →
          nuMap G ε rk j k U = Wᴴ * qubitApply U ![(⟨s(j, l), hjl⟩ : G.edgeSet), ⟨s(j, k), hjk⟩] * W) ∧
    ∀ (l : Fin m) (hkl : G.Adj k l), l ≠ j →
      ∃ W : EOp G.edgeSet, W ∈ unitary (EOp G.edgeSet) ∧
        W ∈ Submonoid.closure {g | IsSymplecticGateOn (edgesAt G j k) g} ∧
        W * bTilde G j * Wᴴ = qubitApply (op1 pauliZ) ![(⟨s(j, k), hjk⟩ : G.edgeSet)] ∧
        W * bTilde G k * Wᴴ = qubitApply (op1 pauliZ) ![(⟨s(k, l), hkl⟩ : G.edgeSet)] ∧
        W * aTilde G ε rk j k * Wᴴ = -(qubitApply (op1 pauliY) ![(⟨s(j, k), hjk⟩ : G.edgeSet)] *
          qubitApply (op1 pauliX) ![(⟨s(k, l), hkl⟩ : G.edgeSet)]) ∧
        ∀ U : Op 2, IsParityPreserving U →
          nuMap G ε rk j k U = Wᴴ * qubitApply U ![(⟨s(j, k), hjk⟩ : G.edgeSet), ⟨s(k, l), hkl⟩] * W := by sorry

end FermionicQC
